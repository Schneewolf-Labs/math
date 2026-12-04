import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part029
noncomputable def c0M : Machine 4 := unpackMachine4 820995207
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330cf803300c8cc1003403e0c040013004f000000c000300f01
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 824195207
noncomputable def c1tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30013303cc00004f000000c00f003f00
noncomputable def c1tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3700d3034cc13c040c1c30400d
noncomputable def c1tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1tll c1tlr
noncomputable def c1trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfb3323cc8c323c34032c0c8332
noncomputable def c1trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303cf0330cfb33e00cc333
noncomputable def c1tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1trl c1trr
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1t⟩
theorem c1tll_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tll.values = true := by
  decide +kernel
theorem c1tlr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tlr.values = true := by
  decide +kernel
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1tll c1tlr (by decide +kernel) c1tll_closed c1tlr_closed
theorem c1trl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1trl.values = true := by
  decide +kernel
theorem c1trr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1trr.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1trl c1trr (by decide +kernel) c1trl_closed c1trr_closed
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 827395227
noncomputable def c2t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc00d00c80f2303000100030003000c01
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2t⟩
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  decide +kernel
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 827395247
noncomputable def c3tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d300400dc037c0c0007c000000c003033001
noncomputable def c3tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cfcf200fb03e03cb0f2c0c8c32f0c8cf2
noncomputable def c3t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c3tl c3tr
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c3t⟩
theorem c3tl_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tl.values = true := by
  decide +kernel
theorem c3tr_closed : every (GhostNGram.checkLocal c3M c3S 1) c3tr.values = true := by
  decide +kernel
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 1) c3t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c3tl c3tr (by decide +kernel) c3tl_closed c3tr_closed
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 827395267
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d300400dc037c0c0007c000000c003033001
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cfcf200fb03e03cb0f2c0c8c32f0c8cf2
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 827395287
noncomputable def c5tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d300400dc037c0c0007c000000c003033001
noncomputable def c5tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cfcf200fb03e03cb0f2c0c8c32f0c8cf2
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c5t⟩
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tl.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 1) c5tr.values = true := by
  decide +kernel
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 1) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 827395427
noncomputable def c6tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d300400dc037c3c0007c000000c0030f3001
noncomputable def c6tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cfcf200fb03e03cb0f2c0c8c32f0c8cf2
noncomputable def c6t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c6tl c6tr
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c6t⟩
theorem c6tl_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tl.values = true := by
  decide +kernel
theorem c6tr_closed : every (GhostNGram.checkLocal c6M c6S 1) c6tr.values = true := by
  decide +kernel
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c6tl c6tr (by decide +kernel) c6tl_closed c6tr_closed
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 827395467
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d300400dc037c3c0007c000000c0030f3001
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0cfcf200fb03e03cb0f2c0c8c32f0c8cf2
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 827395527
noncomputable def c8tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc040fc0004c010f00c3c0000c003c00f3c
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300f833e00cc0323304fc100340f2
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c8t⟩
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  decide +kernel
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 830595207
noncomputable def c9tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d00c800dc034c0d00070010000c00f000c01
noncomputable def c9tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3c0f803330cbc3200fb033
noncomputable def c9t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c9tl c9tr
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c9t⟩
theorem c9tl_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tl.values = true := by
  decide +kernel
theorem c9tr_closed : every (GhostNGram.checkLocal c9M c9S 1) c9tr.values = true := by
  decide +kernel
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c9tl c9tr (by decide +kernel) c9tl_closed c9tr_closed
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 1182595227
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc00d00c80f2303000100030003000c01
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 1204995447
noncomputable def c11tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37cfc0007c01f0f00fc0000c0030f0cfc
noncomputable def c11tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303330fbc3e00cccf2f03403203cbcf2
noncomputable def c11t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c11tl c11tr
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c11t⟩
theorem c11tl_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tl.values = true := by
  decide +kernel
theorem c11tr_closed : every (GhostNGram.checkLocal c11M c11S 1) c11tr.values = true := by
  decide +kernel
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c11tl c11tr (by decide +kernel) c11tl_closed c11tr_closed
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 1172995487
noncomputable def c12tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3203c8f3c000400d3c00c3c0000c000c0033c
noncomputable def c12tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3f0cc3330f38fce00cff33
noncomputable def c12t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c12tl c12tr
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12tl_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tl.values = true := by
  decide +kernel
theorem c12tr_closed : every (GhostNGram.checkLocal c12M c12S 1) c12tr.values = true := by
  decide +kernel
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c12tl c12tr (by decide +kernel) c12tl_closed c12tr_closed
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 1179395487
noncomputable def c13tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2000400d00c8c3c0000c003c00f3c
noncomputable def c13tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333338fce00cc333
noncomputable def c13t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c13tl c13tr
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c13t⟩
theorem c13tl_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tl.values = true := by
  decide +kernel
theorem c13tr_closed : every (GhostNGram.checkLocal c13M c13S 1) c13tr.values = true := by
  decide +kernel
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c13tl c13tr (by decide +kernel) c13tl_closed c13tr_closed
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 8491435207
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f00c8c3200f8c010037c000000c000004c0d
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 21291435207
noncomputable def c15tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc07cc00004c013c03f000000c00f0000c0
noncomputable def c15tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cc803e00cc0320034c0d3c34c32
noncomputable def c15t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c15tl c15tr
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15tl_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tl.values = true := by
  decide +kernel
theorem c15tr_closed : every (GhostNGram.checkLocal c15M c15S 1) c15tr.values = true := by
  decide +kernel
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c15tl c15tr (by decide +kernel) c15tl_closed c15tr_closed
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 22571435207
noncomputable def c16tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf010307cc00004c013c03f000000c00f000cc0
noncomputable def c16tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3200f803300c8c32303430d3c34332
noncomputable def c16t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c16tl c16tr
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16tl_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tl.values = true := by
  decide +kernel
theorem c16tr_closed : every (GhostNGram.checkLocal c16M c16S 1) c16tr.values = true := by
  decide +kernel
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c16tl c16tr (by decide +kernel) c16tl_closed c16tr_closed
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 827435227
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc00d00c80f2303000100030003000c01
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 827435267
noncomputable def c18tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x4ffccfff33f3cc0cf30f3cc0ff30f0ccfc03030cc0c03000000c00330003c033f0cc
noncomputable def c18tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f200fc833f23c3c800f20c3cbf0f2300cbc00d000c8000d3c007f00130037c032
noncomputable def c18tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c18tll c18tlr
noncomputable def c18trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f830fe3c3f8c0fefc0f800fef03f8303e300fbc03efffc80ff20ffc8fff2000f8f03e
noncomputable def c18trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0330c0ccf033ffff83ffe3fff8003333ffbf3fe03ff833fe30ffbc3fe3cffbcffe
noncomputable def c18tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c18trl c18trr
noncomputable def c18t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c18tl c18tr
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c18t⟩
theorem c18tll_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tll.values = true := by
  decide +kernel
theorem c18tlr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tlr.values = true := by
  decide +kernel
theorem c18tl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c18tll c18tlr (by decide +kernel) c18tll_closed c18tlr_closed
theorem c18trl_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trl.values = true := by
  decide +kernel
theorem c18trr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18trr.values = true := by
  decide +kernel
theorem c18tr_closed : every (GhostNGram.checkLocal c18M c18S 2) c18tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c18trl c18trr (by decide +kernel) c18trl_closed c18trr_closed
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 2) c18t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c18tl c18tr (by decide +kernel) c18tl_closed c18tr_closed
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 827435287
noncomputable def c19tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc83001cc004000d3c033f00c0000030000c0300001
noncomputable def c19tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c033f00f80033300cc003e0c3c8f0f2fc3c8c03e
noncomputable def c19t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c19tl c19tr
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c19t⟩
theorem c19tl_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tl.values = true := by
  decide +kernel
theorem c19tr_closed : every (GhostNGram.checkLocal c19M c19S 2) c19tr.values = true := by
  decide +kernel
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 2) c19t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c19tl c19tr (by decide +kernel) c19tl_closed c19tr_closed
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 2113835207
noncomputable def c20t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c8033000400d0000c00f000c0d
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c20t⟩
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  decide +kernel
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 8513835207
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c8033000400d0000c00f000c0d
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 9793835207
noncomputable def c22t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c8033000400d0000c00f000c0d
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  decide +kernel
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 11073835207
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03230c8033000400d0000c00f000c0d
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 16213035207
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c320038c010037c000000c000004c0d
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 16245035207
noncomputable def c25tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc07cc00004c013c03f000000c00f0000c0
noncomputable def c25tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cc803e00cc0320034c0d3c34c32
noncomputable def c25t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c25tl c25tr
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c25t⟩
theorem c25tl_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tl.values = true := by
  decide +kernel
theorem c25tr_closed : every (GhostNGram.checkLocal c25M c25S 1) c25tr.values = true := by
  decide +kernel
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c25tl c25tr (by decide +kernel) c25tl_closed c25tr_closed
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 16248235207
noncomputable def c26tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf010307cc00004c013c03f000000c00f000cc0
noncomputable def c26tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3200f803300c8c32303430d3c34332
noncomputable def c26t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c26tl c26tr
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26tl_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tl.values = true := by
  decide +kernel
theorem c26tr_closed : every (GhostNGram.checkLocal c26M c26S 1) c26tr.values = true := by
  decide +kernel
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c26tl c26tr (by decide +kernel) c26tl_closed c26tr_closed
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 21313835207
noncomputable def c27tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x40c0f300f000000c00f003f00
noncomputable def c27tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3200cc0320034c0d3c34c32
noncomputable def c27t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c27tl c27tr
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27tl_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tl.values = true := by
  decide +kernel
theorem c27tr_closed : every (GhostNGram.checkLocal c27M c27S 1) c27tr.values = true := by
  decide +kernel
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c27tl c27tr (by decide +kernel) c27tl_closed c27tr_closed
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 22593835207
noncomputable def c28tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13303cc00004f000000c00f003f00
noncomputable def c28tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cc8f3200cc032303430d3c34c32
noncomputable def c28t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c28tl c28tr
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28tl_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tl.values = true := by
  decide +kernel
theorem c28tr_closed : every (GhostNGram.checkLocal c28M c28S 1) c28tr.values = true := by
  decide +kernel
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c28tl c28tr (by decide +kernel) c28tl_closed c28tr_closed
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 23873835247
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc32303403203c8001c007c000000c00303000d
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 23873835287
noncomputable def c30tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8303200034300dcc034f00cfc030f0000000030000c0300001
noncomputable def c30tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ff00fcc033f00cc003f3c3cbf0f2003c830f2cc3c80033
noncomputable def c30t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c30tl c30tr
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c30t⟩
theorem c30tl_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tl.values = true := by
  decide +kernel
theorem c30tr_closed : every (GhostNGram.checkLocal c30M c30S 2) c30tr.values = true := by
  decide +kernel
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 2) c30t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c30tl c30tr (by decide +kernel) c30tl_closed c30tr_closed
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 23873835327
noncomputable def c31t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc32303403203c8c0c0007c000000c00003000d
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c31t⟩
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  decide +kernel
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 23873835347
noncomputable def c32t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c003030c0d
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  decide +kernel
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 23873835387
noncomputable def c33t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c003030c0d
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  decide +kernel
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 23873835427
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c0030f0c0d
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 23873835527
noncomputable def c35tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c03f03c0ff00c3c3c03f000000c00f003cc0
noncomputable def c35tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3203c80333c340320c0400d3034c32
noncomputable def c35t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c35tl c35tr
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35tl_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tl.values = true := by
  decide +kernel
theorem c35tr_closed : every (GhostNGram.checkLocal c35M c35S 1) c35tr.values = true := by
  decide +kernel
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c35tl c35tr (by decide +kernel) c35tl_closed c35tr_closed
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 23873835547
noncomputable def c36tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x400df0f0f3cfcf3f00f303c000000c003c00c3c
noncomputable def c36tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f33c80330cccc323cc8ccd3c340cd00c80f2
noncomputable def c36t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c36tl c36tr
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36tl_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tl.values = true := by
  decide +kernel
theorem c36tr_closed : every (GhostNGram.checkLocal c36M c36S 1) c36tr.values = true := by
  decide +kernel
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c36tl c36tr (by decide +kernel) c36tl_closed c36tr_closed
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 23873835587
noncomputable def c37tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34ffc0004c3c0000c00f000cfc
noncomputable def c37tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3f200c8c3203c8033
noncomputable def c37t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c37tl c37tr
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c37t⟩
theorem c37tl_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tl.values = true := by
  decide +kernel
theorem c37tr_closed : every (GhostNGram.checkLocal c37M c37S 1) c37tr.values = true := by
  decide +kernel
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c37tl c37tr (by decide +kernel) c37tl_closed c37tr_closed
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 25157035207
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00cc0f3003803230c8c0e00340013004c000003000f000c0d
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 25160235207
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc0e00c8c3200cf0010037c000000c000004c0d
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 25163435207
noncomputable def c40tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323037c0d00cb0010037c000000c00000700d
noncomputable def c40tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce3f38ccef3383cef0380ce003b00e303b0ce
noncomputable def c40tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c40tll c40tlr
noncomputable def c40trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfcc0f3c3ccc3300cf033f0cccf3
noncomputable def c40trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffc0fcc3ff0fccff
noncomputable def c40tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c40trl c40trr
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c40t⟩
theorem c40tll_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tll.values = true := by
  decide +kernel
theorem c40tlr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tlr.values = true := by
  decide +kernel
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c40tll c40tlr (by decide +kernel) c40tll_closed c40tlr_closed
theorem c40trl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trl.values = true := by
  decide +kernel
theorem c40trr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40trr.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c40trl c40trr (by decide +kernel) c40trl_closed c40trr_closed
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 25166635207
noncomputable def c41tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d3037c0d00070010000c00f00000d
noncomputable def c41tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccfceff38033f038cce30cbc32303bcce
noncomputable def c41tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c41tll c41tlr
noncomputable def c41trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3f33fcfff333cfcf3f0cc0f3c3cc3f3
noncomputable def c41trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff30ffc3f03ffcff
noncomputable def c41tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c41trl c41trr
noncomputable def c41t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c41tl c41tr
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c41t⟩
theorem c41tll_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tll.values = true := by
  decide +kernel
theorem c41tlr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tlr.values = true := by
  decide +kernel
theorem c41tl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c41tll c41tlr (by decide +kernel) c41tll_closed c41tlr_closed
theorem c41trl_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trl.values = true := by
  decide +kernel
theorem c41trr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41trr.values = true := by
  decide +kernel
theorem c41tr_closed : every (GhostNGram.checkLocal c41M c41S 1) c41tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c41trl c41trr (by decide +kernel) c41trl_closed c41trr_closed
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c41tl c41tr (by decide +kernel) c41tl_closed c41tr_closed
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 25176235207
noncomputable def c42t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f30c8c0e00cc00d3037c000000c000004032
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c42t⟩
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  decide +kernel
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 25179435207
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc0e30c800e00cc00d3037c000000c000004032
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 25189035207
noncomputable def c44t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc03f30c8c3e00cc00d3037c000000c000004032
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c44t⟩
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  decide +kernel
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 25195435207
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fbcfe30f8c32f0cbc3ef03400d3037c000000c000004032
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0f3fff80330fcfc3f
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 25198635207
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ffbc3200c8c3230f800d3037c000000c000007c0d
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f3f0cc0f300fc0ff
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 1157035227
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc00d00c80f2303000100030003000c01
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 1160235227
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc00d00c80f2303000100030003000c01
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 1163435227
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc00d00c80f2303000100030003000c01
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 1166635227
noncomputable def c50t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc00d00c80f2303000100030003000c01
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  decide +kernel
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 1173035227
noncomputable def c51t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc00d00c80f2303000100030003000c01
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  decide +kernel
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 1176235227
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc00d00c80f2303000100030003000c01
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 1179435227
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc00d00c80f2303000100030003000c01
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 1182635227
noncomputable def c54t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc00d00c80f2303000100030003000c01
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  decide +kernel
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 1189035227
noncomputable def c55t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc00d00c80f2303000100030003000c01
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  decide +kernel
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 1192235227
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc00d00c80f2303000100030003000c01
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 1205035227
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c03030c0303330000030003000f00
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f200f800d30043013c04032
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 1208235227
noncomputable def c58tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4cc03030f0ccc00f00000300030030c0
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330cc80f200f830d3c040c10034032
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  decide +kernel
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 1211435227
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc00d00c80f2303000100030003000c01
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 2433835247
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc32303403203c8001c007c000000c00303000d
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 3713835247
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc32303403203c8001c007c000000c00303000d
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 4993835247
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc32303403203c8001c007c000000c00303000d
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 6273835247
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc32303403203c8001c007c000000c00303000d
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 8833835247
noncomputable def c64t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc32303403203c8001c007c000000c00303000d
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  decide +kernel
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 10113835247
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc32303403203c8001c007c000000c00303000d
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 11393835247
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc32303403203c8001c007c000000c00303000d
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 12673835247
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33003cc32303403203c8001c007c000000c00303000d
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 15233835247
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc32303403203c8001c007c000000c00303000d
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 17793835247
noncomputable def c69t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc32303403203c8001c007c000000c00303000d
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c69t⟩
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  decide +kernel
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 21633835247
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1c007cc03030f0c3c03f000000c00f0000c0
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc323cc80f23034f0dcc070c10034032
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 22913835247
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0073013030f0c0007f003303c000000c003c03cc0
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f0cc8f3203c8f0d00c8c0dc30400d0c34c32
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 24193835247
noncomputable def c72t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fcc32303403203c8001c007c000000c00303000d
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  decide +kernel
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 1157035267
noncomputable def c73t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3033003c80032300c800ce00034300c00007300000000300000030c00d
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c73t⟩
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  decide +kernel
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 1160235267
noncomputable def c74t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c0cc00f2000c8c0320033800010003730000000030000c030c00d
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c74t⟩
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  decide +kernel
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 1163435267
noncomputable def c75t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc303300038c032003c800ce3003400010003730000000030000c0300032
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c75t⟩
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  decide +kernel
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 1173035267
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x40c01cc300300c0f0333c0000c0330000000030000f0033300
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc3c33003c800ce000ccc032330c8c30d30034cc0d000c8c332
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 2) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 2) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 1176235267
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x301000343c0ccc300300c000073c000cc0330000000030000f0033300
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330f0cc00ce30cc800f2000ccc032030c8c30d03034cc0d000c8cc32
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 1179435267
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xd300343c0ccc300300c000073c00ccc0330000000030000f00030c0
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc330f0cc0033003c800ce0c0cccc3200cc8003200c34c30d300c8c332
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 1182635267
noncomputable def c79tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032003c8c00d00004000d000cb300c0cc3330000000030000c033330c
noncomputable def c79tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf33330c0cf303300ccc0cce3333800ce033c8ccf2303380033
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c79t⟩
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tl.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tr.values = true := by
  decide +kernel
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 1189035267
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330c0cc00f2000c8c032003f800010003730000000030000c030c00d
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 1205035267
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c04000d0f03333c00c0300001cfc033c000fc0330000000030000f00003c0
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330f0cc00fe33cc800f2000ccc032030c8cf0d03034cc0d000c8cc32
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 1208235267
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x34c00d00004300c0f03003c10cf033c00cfc0330000000030000f00333c0
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc330f0cc0033003c800fe0c0cccc3203cc8003203c34cf0d300c8cf32
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 1211435267
noncomputable def c83tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff30ffcc3cf33f0cc0cf33f3cc0c330f00cfc03330000000030000c030f0cc
noncomputable def c83tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc8f3f2fc3c830f23c3c803f2f00c80032300c8c00d00004000df003400f2
noncomputable def c83tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c83tll c83tlr
noncomputable def c83trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff8c3fe3c3fbc0fe0c3fbf0fe003f8c03ef00f8fff203fc83ff2fffc8c0fe
noncomputable def c83trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0cc00333fffbfffe0c0cccffef3ffbf3fe0cff8f3fe03ff83ffe
noncomputable def c83tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c83trl c83trr
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c83t⟩
theorem c83tll_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tll.values = true := by
  decide +kernel
theorem c83tlr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tlr.values = true := by
  decide +kernel
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c83tll c83tlr (by decide +kernel) c83tll_closed c83tlr_closed
theorem c83trl_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trl.values = true := by
  decide +kernel
theorem c83trr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83trr.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 2) c83tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c83trl c83trr (by decide +kernel) c83trl_closed c83trr_closed
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 2) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 1214635267
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c800f200034c00d000c833cc0ff3330000000030000c0300001
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc303300fcc33f303ff8cffe003f8c0fe30ff80033
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 2) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 2) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 17793835387
noncomputable def c85t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c003030c0d
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  decide +kernel
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 2433835427
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 3713835427
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 4993835427
noncomputable def c88t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c88t⟩
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  decide +kernel
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 6273835427
noncomputable def c89t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c89t⟩
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  decide +kernel
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 8833835427
noncomputable def c90t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c90t⟩
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 1) c90t.values = true := by
  decide +kernel
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 10113835427
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 11393835427
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 12673835427
noncomputable def c93t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c93t⟩
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  decide +kernel
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 15233835427
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0d00c80f230f00010000c00f00000d
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 17793835427
noncomputable def c95t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c0030f0c0d
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c95t⟩
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  decide +kernel
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 21633835427
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0303cc030f0f000000c00f003f00
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f200ccf0d0c0400d3034032
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 22913835427
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cc80f200ccf0d0034c0d0c34032
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 24193835427
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0d00c80f230f00010000c00f00000d
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 25473835427
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0340320037ffc0004c0df3f3c3c33f3c000000c0030f0ffc
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0f30fc80330fcfc3f
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 1157035447
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e00cc0f2003403200380013004c00000300030f3c01
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 1163435447
noncomputable def c101t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cc00ce000cc000e300c800f20c038c00d3c004000d0c0f000000c0033000000040032
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c101t⟩
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  decide +kernel
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 1173035447
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e00cc0f200340320038001300403c0000c0030f3c01
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 1176235447
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc03203c8c0e0007c010000c0030f000d
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 1179435447
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00cc03203c800e0007c010000c0030f000d
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 1208235447
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc04001f004c3c0000c003c00f3c
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf3e00cc0f200340cd00c8c3e
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 3713835467
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30370010034c3c0000c00f000001
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0f200c8c32f0c8033
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 6273835467
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d000400d3034c3c0000c00f003c3c
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0cc00f303fcf2f0c80f233c8033
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 8833835467
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df0f0001003403c0000c00f000c3c
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c0f200c8c32f0c8033
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 10113835467
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f03c8032f0c803330340010037c000000c0030f3c0d
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 12673835467
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f03c8032f0c803330340010037c000000c0030f3c0d
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 15233835467
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f03c8032f0c803330340010037c000000c0030f3c0d
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 17793835467
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fc0f230cbc3200cfc0d0034c0d30f00003003c000004032
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 22913835467
noncomputable def c113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c37c0d0c3400dfcf00010304c0d
noncomputable def c113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c113tll c113tlr
noncomputable def c113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8332fcc80320334ccdf337c32
noncomputable def c113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f00cc33300ffc3f
noncomputable def c113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c113trl c113trr
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c113t⟩
theorem c113tll_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tll.values = true := by
  decide +kernel
theorem c113tlr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tlr.values = true := by
  decide +kernel
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c113tll c113tlr (by decide +kernel) c113tll_closed c113tlr_closed
theorem c113trl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trl.values = true := by
  decide +kernel
theorem c113trr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113trr.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c113trl c113trr (by decide +kernel) c113trl_closed c113trr_closed
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 1163435487
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xdc0037f03c0000700010c0f3303c000003000cc000f03c
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cb00f2303cbc0f2300cbc032f00340032c00c800f2
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0ce0c33800cec0338c0cec0038c00e3c3cbf0f20003bc00e
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc3033cc0ccf033c00ccc0333c33bf0ce000cfc033
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 1173035487
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8f3c000400d3c00c3c0000c000c0033c
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff300cfc3333383ce3f3bf33
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 1176235487
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc340010034c3c0000c003c00f3c
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cc03303c8cce3f3bc33
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 1) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 1179435487
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80010034c3c0000c003c00f3c
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cc0330c38cce3f3bc33
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 1208235487
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32000400d0f34c3c0000c003c00f3c
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc3333f8ffe00cc333
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 8542659207
noncomputable def c119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc00f003803230c8c0e00f4c01f007c000000c000004c3d
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c119t⟩
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  decide +kernel
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 21342659207
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc04f010004c01f007f000303c000000c003c03cc0
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f0038c0e3c3803230c8c3df30403d3cf4f32
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 22622659207
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x304cc13c04c01f007f01f303f003303c000000c003c00001
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc03f0c3800e3038f0e0cc803230c833d00f4c3d3cf4f32
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1182659227
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc03d00c80f2303000100030003000c01
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 1182659267
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf2000c8c032000f43001cc004c03dccc33300c0cc3330000000030000c0300001
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccf3333cc0cc00330c0cc03330333800ce30338000e033c8ccf230038ccce
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 187459287
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf4c03dc00043001cc004f00cfc03330000000030000c0300001
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000fc003000f8c03ef00f830f23c3cbc032000c8c032003cbf0f2
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 251459287
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc8c03df00f4003d0c0073001c00f400013c033f00c0c03000000c0033000cc0330001
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000fc03e3000f003efc3c8003e300fb30f2f03c830f2c03c8c032f00c800f2303c8f0f2
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 443459287
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03203c803e0004c010000c00303003d
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 507459287
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03203c803e0004c010000c00303003d
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 763459287
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d300f400010c00730010c030f00c000003000cc003f00c
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00ccc03ef00f8c0333c3cbf0f2000c800f20c3c8003e
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 827459287
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d000043001cc004f00c0000030000c033f00c
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c033300fbc03e300cff0f2003c830f23c3c8003e
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 2) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1083459287
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf013304f0c0004c013300fc00000c003c00c0c
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f303c803e00f433d00c833e
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1147459287
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc10004c013c04c0c0000c003c00f0c
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cc03e00f403203c833e
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 251459487
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d000043001cc004303c000003000cc003f03c
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f003000fbc03e3c00cf0f2000cbc032003cbf0f2
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3f00), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 126659487
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 766659227
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03d00c803e303000100030003000c01
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 766659267
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d300f400010c00730010c030f00c000003000cc003f00c
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc00f30c3ccf0f3000f8c03e000c8c032f00cbc03e
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 766659287
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d300f400010c00730010c030f00c000003000cc003f00c
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc00f30c3ccf0f3f00f8c033000c8003e300fbc033
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 2) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 8510659207
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f013007c013c04f000000c000c00001
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8f3e03cc03200f4c3d3cf403e
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 21310659207
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc07c010c04f010f000010000c003c00c01
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e3cf80f33cf4032ff0403d30f403e
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 2238659207
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200f80f30004c010003000300003d
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 1214659267
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2300403d00c8fcc0000c003330001
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcf3fec0fb0fe0ff80f3
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 85075207
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0300f4032003800100030003000c01
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 94675207
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c03200380030004c010003000300003d
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 117075207
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c03e300c03d0c04f0100c800103030c0cc00000c000c003c00c01
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 120275247
noncomputable def c144tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c303cc0cf300c00ccc00030c000000c0000c00330c0
noncomputable def c144tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc10c30730c10330400c1c00043001cc00700c1
noncomputable def c144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c144tll c144tlr
noncomputable def c144trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc332000c8c03200cc8033dcf304003d300f4c33d
noncomputable def c144trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc30c30f30c30f30c3003300f8033e30cfb3003
noncomputable def c144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c144trl c144trr
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c144t⟩
theorem c144tll_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tll.values = true := by
  decide +kernel
theorem c144tlr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tlr.values = true := by
  decide +kernel
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c144tll c144tlr (by decide +kernel) c144tll_closed c144tlr_closed
theorem c144trl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trl.values = true := by
  decide +kernel
theorem c144trr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trr.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c144trl c144trr (by decide +kernel) c144trl_closed c144trr_closed
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 120275267
noncomputable def c145tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5d8b1373005768c4dcc0003a31371055a2000108015d8b1373055a20001020003800271000000000402d550000100055400010200038b13710
noncomputable def c145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a00230a4000004ea9d000189baa7556a8002c29ad540462d30000000220105540162d32b550058b4c05540462d300002313201
noncomputable def c145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2980072994608) c145tll c145tlr
noncomputable def c145trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b5ae26cdaaaaac01627580006264382002b89b36a815ae26cdaa056b89babb6b5ae26eaed05542c4d966b550b13659002b89babb40000044382
noncomputable def c145trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad6a8c4d4eeb5a8b1353b002a8c4d4ec15aa31353b002a00094ec00a8b1353baaac000a38aaab00088e255aa000148c15a8b1353b
noncomputable def c145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1149398) c145trl c145trr
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932120521413) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x46002c2313162600200010000), (unpackWindows 8 3 5 0xaaacab56b5a82b5002b5aa81550000), c145t⟩
theorem c145tll_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tll.values = true := by
  decide +kernel
theorem c145tlr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tlr.values = true := by
  decide +kernel
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2980072994608) c145tll c145tlr (by decide +kernel) c145tll_closed c145tlr_closed
theorem c145trl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145trl.values = true := by
  decide +kernel
theorem c145trr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145trr.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1149398) c145trl c145trr (by decide +kernel) c145trl_closed c145trr_closed
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932120521413) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 120275287
noncomputable def c146tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1550118b4c55540462d32155000042055a000010821680000420000e8c4dc40003cf13710000000004001550000408000e0009c415550000420
noncomputable def c146tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2aa6a313760b41a8c4dd821686278b4caa9a0021d82d068008760555589e2d321556278b4c55a00462d321680118b4c055589e2d315686278b4c
noncomputable def c146tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290560895820) c146tlll c146tllr
noncomputable def c146tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa313c29aaaa8c4f0a400a8008c29aaaa00230a6d0a8008c2900013c4c804000004ea9db41b3c4dd80000000220100008c4c804000626ea9d
noncomputable def c146tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1555626eab5855589baad5568010eab585a0043aad4155626eab50554043aad5555010eab5002b3c4f0a6aaacf13c29b42b3c4f0a6155010eab5
noncomputable def c146tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3095231806505) c146tlrl c146tlrr
noncomputable def c146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2930995443552) c146tll c146tlr
noncomputable def c146trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1189d60554046275ad0b4f13c4100000110e080006264382aaac8c4f106d0b2313c4185a189baad6aab0008c41b42c0023106aab4f13c41
noncomputable def c146trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15501186da55540461b6a15562789d655a189e275a16862789d6000189e275815562789d68554046275956801189d685a0046275955562789d6
noncomputable def c146trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1465927174614) c146trll c146trlr
noncomputable def c146trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d0a800853b002a8c4d4ee16862786da002a00094eeaaa800853b555589e1b6a15562786da55a00461b6a16801186da055589e1b6956862786da
noncomputable def c146trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb42d3c4e18eaab2313863b42c8c4e18eaab4f13863b42b3c4d4eeaab0008863b42a8c4d4ec00acf1353baaab3c4d4eed0b0008863
noncomputable def c146trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932023047483) c146trrl c146trrr
noncomputable def c146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290560894682) c146trl c146trr
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1471129512629) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x189e008c4f13462600200010000), (unpackWindows 11 3 5 0x1685aaab5a15aaaa00561682ad08554aaa81550000), c146t⟩
theorem c146tlll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlll.values = true := by
  decide +kernel
theorem c146tllr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tllr.values = true := by
  decide +kernel
theorem c146tll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290560895820) c146tlll c146tllr (by decide +kernel) c146tlll_closed c146tllr_closed
theorem c146tlrl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlrl.values = true := by
  decide +kernel
theorem c146tlrr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlrr.values = true := by
  decide +kernel
theorem c146tlr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3095231806505) c146tlrl c146tlrr (by decide +kernel) c146tlrl_closed c146tlrr_closed
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2930995443552) c146tll c146tlr (by decide +kernel) c146tll_closed c146tlr_closed
theorem c146trll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trll.values = true := by
  decide +kernel
theorem c146trlr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trlr.values = true := by
  decide +kernel
theorem c146trl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1465927174614) c146trll c146trlr (by decide +kernel) c146trll_closed c146trlr_closed
theorem c146trrl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trrl.values = true := by
  decide +kernel
theorem c146trrr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trrr.values = true := by
  decide +kernel
theorem c146trr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932023047483) c146trrl c146trrr (by decide +kernel) c146trrl_closed c146trrr_closed
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290560894682) c146trl c146trr (by decide +kernel) c146trl_closed c146trr_closed
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1471129512629) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 120275327
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc300f8c0300c803d0cf4332300700c0004c00000300033000c1
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 120275347
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc300f8c0300c803d0cf4332300700c0004c00000300033000c1
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 120275387
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc300f8c0300c803d0cf4332300700c0004c00000300033000c1
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 120275427
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30330c00f303300000000c0000c00030c0
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330430c1cc307300130cf000010c00400c1
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49212) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf8003200cc8033dcf304003d300f4c33d
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30f30c30f30f300300cf8c33e0c00c30c3
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49212) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 120275447
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c1cc3073001000043001003043cc0300f0300000000c0000c300c33c
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30f30cc33e300f8033e0c00c003200cc8003d0f3073cc100cf4003e
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 120275487
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc1cc3040cc1003043001cc00430c130cf03cc0300f0300000000c0000c3000001
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30f3cc30c30c3003cc00f30c300cf8003e300f80032000f4033d00cc8c33e
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 120275527
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc300f8c0300c803d0cf4332300703c0004c00000300033000c1
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 120275547
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x13004cc0c0f333ccc00f00000300030030c0
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03330c03e0cf8c030cf40320304cc100f4332
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 120275587
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc300f8c0300c803d0cf4332300703c0004c00000300033000c1
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 126675227
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e003000100030003000c01
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 126675247
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e003000100030003000c01
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 126675267
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e003000100030003000c01
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 126675287
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300c803e000c0013004c000003000003003d
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 126675327
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e003000100030003000c01
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 126675347
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e003000100030003000c01
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 126675367
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e003000100030003000c01
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 126675387
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300c803e000c0013004c000003000003003d
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 126675427
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 126675447
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 126675487
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 126675527
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c03030c000f330000030003000f00
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300f8c033c0c03d30043013c04032
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 126675547
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x1300433c00f303cccf0f00c300c000003000cc00cc0
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc30cf8c033c0c0320cc803d0304cc10cf403e
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 126675567
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4cfc0ff0ffc00f0c3c000300030000fc
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe300c0c30fc803e00f403203c80fe
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 126675587
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 23617875267
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d000c80001000f4c03d0c030f00c000003000cc003f00c
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00ff3003000fcc03f3c3cbf0f2f00c800f20c3c83003
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 23617875287
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2c00cc03000403d0000c003030032
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 789075387
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3300c800e3038c01f00400c0000c00000403d
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part029

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part029
noncomputable def c174M : Machine 4 := unpackMachine4 789075527
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cccf0e30cc032f30403d30383010007c0103000003000f0000f3f01
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 789075567
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0130f0f3c0004f000000c000c0003c
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333c380ce30cc0f2f30403d00c8c0e
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 8478675207
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c8c0e30cfc010000c00000403d
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 21278675207
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc333cccc0e00f40323c3bf01f00430103000003000f000007cc1
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 821075227
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03d00c8c3e03300010000c000033c01
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 821075247
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300f403230f80010000c000333c01
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 821075267
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010007c010c040c00000c003c000cc
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccf3e30ccc3e00f403200f833e
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 821075327
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf333cf8c3300cbcc100f4c3ef0040cc00043000000c003c03f01
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 821075347
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf333cf8c3300cbcc100f4c3e0c04001f004f000000c000333f01
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 821075367
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3df30403d0c04001f007f013330cc00330f000000c000303ccc
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf33cccc33f0cff333cfbc3e0cf8332fcf403230fbf3e
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 821075387
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010007c010c040c00000c003c000cc
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333cf8c330cccc3ef30403d00c833e
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 821075427
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f0c3c0000c00f003c3c
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3e30cc03200f4c3df0f4c3e
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 821075447
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3300c8c3df0f4c3ef007cfc00040fc0000c0033f003d
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 821075467
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300f403230f80010000c0003f3c01
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 821075527
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001f0043c00000c003c000fc
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccf3e30cc032f307fc100f4c3e
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 821075567
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04ffc0007c010f000fc0000c003c00cfc
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccf3e0ff8c3300c83f2f307fc100f4c3e
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 2104275207
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf40fd030403df0f40013004c0000030003303c01
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc33f0cccf300f8c3ef3f40320ccbc3e
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 4664275207
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc0f4c3df0f7001f007c000000c00000403d
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc3e30cfc3330cbc32f3f4032c0c8c3e
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 14904275207
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00f4c3df0f40010000c00f003c01
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330ffc3ef3f403230f8c33
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 17464275207
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd00f4c3df0f40010000c00f003c01
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30cfc3330fcc3ef3f4032f0cbc3e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 827475227
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333ccc003300c0000c00f0000cc
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00f703d30f70013f33fcc0007c01
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3fcbff230f83f2c0c8c32f0cb3f2
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333ffbffe30cc3fec3f8cfef3fb3fe
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 827475247
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d000c8f001000f4c03d3c333f0cc0000030000c3300001
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033cc0cc00fe303fbc0fefcfc8303e0cfcb33f23cfcb303e
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 827475267
noncomputable def c196tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1f330fccff33c0c0000c00f000ccc
noncomputable def c196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200cb03230c8c3df00403dc0f7c3d
noncomputable def c196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c196tll c196tlr
noncomputable def c196trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec0f8c3ef0f8ff2f3c83f2cfcbff2
noncomputable def c196trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfffe30cf3fe33fbcfe0ff8ffe
noncomputable def c196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c196trl c196trr
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196tll_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tll.values = true := by
  decide +kernel
theorem c196tlr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tlr.values = true := by
  decide +kernel
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c196tll c196tlr (by decide +kernel) c196tll_closed c196tlr_closed
theorem c196trl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196trl.values = true := by
  decide +kernel
theorem c196trr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196trr.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c196trl c196trr (by decide +kernel) c196trl_closed c196trr_closed
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 827475327
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc04001f00430c0000c003c00ccc
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0fe30ccc3e00f40320fc8f3e
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 827475427
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3dfff0001f004cfcf3f3c000000c00f0f0ffc
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc330ff8ffefff80fe33f8c3e00c83f2f0fbcfe
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 827475467
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f00403d00c8ffc0000c0033f0001
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccffefffbcfef0f80fe33f83fe
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 827475527
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04ffc0007c010f00cfc0000c003c003fc
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccf3e03f8c3300c83f2f307fc100f4c3e
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 8510675207
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf30ccf3330f803d00c8f3efc04001f0043000000c003c03cc1
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 21310675207
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc07c010c043c00000c003c00001
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc333cccc3eff0403d00c8f3e
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 1038675267
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03300010c040c00000c003c003c0
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3303ccc33003830e00cc333
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 24065875287
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf403d0cf7fcc0f30fcc0004cccf0300ccf3000003000cc03033ccc
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0fff3ccc3333cc03fffc83f23fc8cf200c80f2f3cb033
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 2389075207
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c0fd00c800e0004c010003000300003d
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 2421075207
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0103030c0000730000030003000f00
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f30ccf33303c0323c0403d03f403e
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 6229075207
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323f0403d03f40010000c003c00cc1
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3f3303cf33c0ccc33cccf0f3
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 6261075207
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4cc13f0403d03000010000c003c00301
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc3cf3f3303f3330cfb03330ccf33
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1182675227
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3004c0c3c30001cc00f00000300030030c0
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc330ccc00e00f403203c80ce
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1182675267
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x32300c80001000f4c03dcc030330c000003000cc003330c
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333ccccc3033cc0cc0333303380cce033c8ccf200338ccce
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1211475247
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03d00004003d300f4f0cc0000030000c333f0cc
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33033303fbc0fe0c0cff3f200fc833f23cfc800fe
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 1214675227
noncomputable def c212tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8fb8002bcd39ee000af34e7b8000bcd0fee0002f348fb8000bcd0fee000af34000fb9efc90003a9b7f24000f79efc900038002a1000000000403dcf0000508000e26dfc93dcf0000528
noncomputable def c212tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfee29b7f4c8fb8a6dfd323e8a9b7f4ce7b826dfd30fe8a9b7f4ce7a2a6dfd339e889b7f4c3fb826dfd30fe889b7f4c8fa2002a8e39e8800aa388fa226dfd323ee09b7f4c
noncomputable def c212tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1093203438136) c212tlll c212tllr
noncomputable def c212tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x39ee6e7bf4c01fc0137970fee6e7bf4c8fa3b9efd339e8ee7bf4c8fb9b9efd323ee5e7bf4ce7b979efd339e8de7bf4c3fa379efd323e8de7bf4c3fb979efd30fe8ee7bf4c
noncomputable def c212tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54c9d01fc0553317dcf4f73e6c01fd3dcf9b3d1f4f73e6c0000000880407f36f3e6cf47cdbcf9b3d1f014de5cf73c013797007f014de5cf73c0537973dcf36f3e6c
noncomputable def c212tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4200209899100) c212tlrl c212tlrr
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3980941557580) c212tll c212tlr
noncomputable def c212trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1fd3dcf71bd1f4f73dc6f47cdbcf7180004f73d9e01fcdbcf71bdcf36f3dc600013da4e0800000443820000dba4e0a3ee000a779f73c0553314fee000a779e7b80029de400036f3d9e
noncomputable def c212trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3d1f4f738f2f73d3dce3cbdcf36f38f201fcdbce3cbd1f36f38f201fd3dce3c807f014e8f2f47c053a3cbd1f014dbe600000136f9807f014dbe6f73c0536f9bdcf014e8f2
noncomputable def c212trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4247537532358) c212trll c212trlr
noncomputable def c212trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23ee29b79fbe7b8a6de7ef9e8a9b79fb3fa2a6de7ee3e8a9b79fb3fb8a6de7ee3ec800a6d3e7b20029b4c00c80026d3000179ed20c0006e7b4833fb20029b4c003a9b79fb
noncomputable def c212trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23ee6e7b9fbe7b9b9ee7ef9e8ee7b9fb3fa3b9ee7ee3e8ee7b9fb3fb9b9ee7ee3ee5e7b9fbe7b979ee7ef9e8de7b9fb3fa379ee7ee3e8de7b9fb3fb979ee7ec003ee7b9fb
noncomputable def c212trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038596603) c212trrl c212trrr
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 10187907) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4200210975941) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1b9eef3da9b7136f3dcdb79814d009a00280010000), (unpackWindows 11 3 5 0x1ee7bd1f00fee7b91f70fee73d18fa27f440038000), c212t⟩
theorem c212tlll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlll.values = true := by
  decide +kernel
theorem c212tllr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tllr.values = true := by
  decide +kernel
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1093203438136) c212tlll c212tllr (by decide +kernel) c212tlll_closed c212tllr_closed
theorem c212tlrl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlrl.values = true := by
  decide +kernel
theorem c212tlrr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlrr.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4200209899100) c212tlrl c212tlrr (by decide +kernel) c212tlrl_closed c212tlrr_closed
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3980941557580) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trll.values = true := by
  decide +kernel
theorem c212trlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trlr.values = true := by
  decide +kernel
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4247537532358) c212trll c212trlr (by decide +kernel) c212trll_closed c212trlr_closed
theorem c212trrl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trrl.values = true := by
  decide +kernel
theorem c212trrr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trrr.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038596603) c212trrl c212trrr (by decide +kernel) c212trrl_closed c212trrr_closed
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 10187907) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4200210975941) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1214675267
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc803d00c8fcc0000c003330001
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcf3fe03fb0fe0ff8c33
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 17870675207
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ef0c8c0ec0cbc3d00c8c32c0f700100f7c000000c000004c3d
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffc0fccf3f3ccc33f33b033f0cc0ff
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 24257875247
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03d00004003d300f4f0cc0000030000c333f0cc
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ffcc0cc00ff303fff3f200fc833f23cfc83033
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 78707227
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 142707227
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 206707227
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 270707227
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 398707227
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 462707227
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 526707227
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 590707227
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 718707227
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc03d00c80f2303000100030003000c01
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 782707227
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc03d00c80f2303000100030003000c01
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 910707227
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033000cc00f2000383033000f400010c004300000000c0000c0300032
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 1038707227
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c03030c0303330000030003000f00
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303c800e00cc03d30043013c04032
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 1102707227
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4cc03030f0ccc00f00000300030030c0
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0f200380330cf40323c040c100f4332
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 1166707227
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc03d00c80f2303000100030003000c01
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1230707227
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc00e00c80f200cc0013004c000003000303003d
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 94707227
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 158707227
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 222707227
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 286707227
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 414707227
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 478707227
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 542707227
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 606707227
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe000c03d00c80f2303000100030003000c01
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 734707227
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc03d00c80f2303000100030003000c01
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 798707227
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc03d00c80f2303000100030003000c01
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 926707227
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cff033000cc00f2000383033000f400010c004300000000c0000c0300032
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 1054707227
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c03030c0303330000030003000f00
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0f2003803d30043013c04032
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 1118707227
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4cc03030f0ccc00f00000300030030c0
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330cc80f2003833d3c040c100f4032
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 1182707227
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe00cc03d00c80f2303000100030003000c01
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 1246707227
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc00e00c80f200cc0013004c000003000303003d
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 110707227
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c03d00c80f2303000100030003000c01
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 238707227
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf4c03d3c00400010c007f0013c03330000c033c00000000c0000c003f00c
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00ff003fc0f8303e3c0f83003fc3c830f23c3cbc032000c8c032003c8003e
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 302707227
noncomputable def c248tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x1c0007300c3c033f00c0c003300000000c000f0000300c
noncomputable def c248tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032f00cbc03d000cb0032000f7003dcc004f001fc004c03d
noncomputable def c248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c248tll c248tlr
noncomputable def c248trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ef00fbf0f2000fb003e0c3cb30f2c03c8c0f2f03c8f0f2
noncomputable def c248trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf003fc00fc0030c00f30030000f0003cc0f8f03efc0f8c003
noncomputable def c248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c248trl c248trr
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c248t⟩
theorem c248tll_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tll.values = true := by
  decide +kernel
theorem c248tlr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tlr.values = true := by
  decide +kernel
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c248tll c248tlr (by decide +kernel) c248tll_closed c248tlr_closed
theorem c248trl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trl.values = true := by
  decide +kernel
theorem c248trr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trr.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c248trl c248trr (by decide +kernel) c248trl_closed c248trr_closed
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 430707227
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c0300f403203c8c0c0004c0000030000030c01
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 494707227
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c03d00c80f2303000100030003000c01
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 558707227
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c03d00c80f2303000100030003000c01
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 814707227
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3300f803203c8c3ef0040013004c000003000303003d
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 942707227
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0f8c3300f803203c8c3ef0040013004c000003000303003d
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 1070707227
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30cc032300403d03c8c0c0330c0000030000030001
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 126707227
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80c300f403203c8c0c0004c0000030000030c01
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 190707227
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c03d00c80f2303000100030003000c01
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 254707227
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c03d00c80f2303000100030003000c01
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 446707227
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3030f00c30030000030003003300
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0f200f803d0004c013c04032
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 510707227
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c330c0303330000030003000f00
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0f200f803d30043013c04032
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 574707227
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc300cc0303330000030003000f00
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30cc80f200f833d3004f0100f4032
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 638707227
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1c300c0c3c3330000030003000f00
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0c0f23c0403d00c803e
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 766707227
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc03d00c80f2303000100030003000c01
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 830707227
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4c0100f4c0c00030003000001
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe03cc03e3ff403203c80fe
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 1086707227
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc3003c0cf0330000030003000f00
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c80f200f8f010004c010c0403d
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1150707227
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c30cc0cf00fc0cc00f00000300030030c0
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc33203c803e00f433d3004f010f04032
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 1278707227
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f300c80f200f80013004c000003000303003d
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 1294707247
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce003cc3230f403203c8001c007c000000c00303003d
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 7694707247
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce003cc3230f403203c8001c007c000000c00303003d
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 8974707247
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce003cc3230f403203c8001c007c000000c00303003d
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 20494707247
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0043013030f0c0007f000303c000000c003c03cc0
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcf3203c80ce3cf4032c30403d30f4c32
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 21774707247
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330103040013030f0cc007f003303c000000c003c03cc0
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3cc80f2033803230c833d00f4c3d3cf4332
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 94707247
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1c007cc03030f0c3c03f000000c00f0000c0
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0cc323cc80f230f4f3dcc070c100f4032
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 158707247
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0073013030f0c0007f003303c000000c003c03cc0
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383030cc8f3203c8f3d00c8c3dc30403d0cf4c32
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 222707247
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0c0cc3230f403203c8001c007c000000c00303003d
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 414707247
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc004c0c3c300013c03f000000c00f003cc0
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3203c80ce3cf4032c30403d30f4c32
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 478707247
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc004c0c3c300013c03f000000c00f003cc0
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3203c80ce3cf4032c30403d30f4c32
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 542707247
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc004c0c3c300013c03f000000c00f003cc0
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3203c80ce3cf4032c30403d30f4c32
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 606707247
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3001cc04c0c3c300013c03f000000c00f003cc0
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c0f2033800300c8c3200f4c3d3cf4f32
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 734707247
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1c007cc03030f0c3c03f000000c00f000cc0
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0cccc323cc80f20cf4f3dc30403d30f4032
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 798707247
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33013c070013c300013007f00f303c000000c003c00c0c
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330ccc30e03c800e033803230c8c3d330403d3cf4f32
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 1054707247
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1c007cc03030f0c3c03f000000c00f0000c0
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0cccc323cc80f230f4f3dcc070c100f4032
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 1118707247
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0073013030f0c0007f003303c000000c003c03cc0
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383330cc8f3203c8f3d00c8c3dc30403d0cf4c32
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 1182707247
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc004c0c3c300013c03f000000c00f003cc0
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccf3203c80ce3cf4032c30403d30f4c32
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 1246707247
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0073013030f0c0007f00f303c000000c003c03fc0
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f303c80ce0ccc03230c8c3dcf0403d3cf4f32
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 126707247
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83c330c8c3d00c80f2c0040cc0007c000000c00303003d
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 254707247
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0f0cc3230f403203c8001c007c000000c00303003d
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 446707247
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x7001ff00c0c3c30f00fc03c000000c000c03cc0
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc323cc80f230f4f3dc3073c100f4032
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 510707247
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0043013030f0c0007f00f303c000000c003c03fc0
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc323cc80f230f4f3dc3073c100f4032
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 574707247
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x1c004c0c3f03fc03c33f003303c000000c003c03cc0
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0f0cf3230c833203c833d3cf403dc3073c130f4032
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 638707247
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0073013030f0c0007f00f303c000000c003c03fc0
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3c303c80fe000c03230c8c3dcf0403d3cf4f32
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 830707247
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0fe0ff8c323ff403203c8c3dc00403d30300003003c000004cfd
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 1086707247
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x7001ff00c0c3c33f00f303c000000c003c003c0
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83f330c8f3203c8c3d3cf73c1cc070c100f4032
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 1150707247
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0073013c33fc03030001f303f003303c000000c003c00fc0
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fccf3230c833203c833d3cf403d0f073c130f4032
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 1278707247
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fccc3230f403203c8001c007c000000c00303003d
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 1907267
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf7f00c00004300c000003000cc000f00c
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c830f23c3cbc032f00f40032300c800f2
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 85107287
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc030c0cfc000c00030300cc00c000003000f000f00
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330100f4c01f004301fc300010c3330c3c33001
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c296tll c296tlr
noncomputable def c296trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00ec3c8cf2f3c8c32f0c803230f7c3dc0c80f2
noncomputable def c296trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30f0030c0f303333bccef0380cec338003
noncomputable def c296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c296trl c296trr
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296trl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296trl.values = true := by
  decide +kernel
theorem c296trr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296trr.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c296trl c296trr (by decide +kernel) c296trl_closed c296trr_closed
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 88307287
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f0c0030c0cf030f00fc03c000000c000c000c0
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfc0403dc0f4301cc04c010007001f004f01
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c800e03cb0f233cb03230cbf3dccf4f3d00cbc32
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3c00c303cc0cccef3380ce303bc0ec338003
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 91507287
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f0c3033cc00033c0c0300f00fc03c000000c000c00cc0
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3d00cb33df0f433d3cf403dc0f43010007001cc04c3d
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc0e0038cf2f3cb00e03c8f32fcc833230cbc32cccb0f2
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30c303000f003cc0f0ce333bf0ecc38f0e033bcce
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 94707287
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300043c0c0000700c03cc0000c00c03303000f000fc003c0000000c00003000c30003300
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c0ccc0300c0c00ce0f0c800f23000c30320f0f400320c0f4030130c04003d030f40c32
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52225) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52225) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 117107287
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300043c0c0000703c03fc0003c00c0330f000f000fc003c0000000c00003000c30003f00
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf033000ccc03003c80c320f0c800fe000c80c3d0f0f4003d03c04cf010c0f43032
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52225) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52225) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 129907287
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f40001c0004003d0c030f00c000003000cc003f00c
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0033c3cbf0f23000c00f2000c8c032f00c830f2
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 193907287
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03df00f4003d000070001c00f7300c3c03330000000030000c033f00c
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc003f000cf0f20c3cb30f2fc3cb00f2303cbc032c00c8c032003cbc0f2
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 385907287
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c03203c80010000c00303003d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 462707287
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00c03203c800e0004c010000c00303003d
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 469107287
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03203c800e0004c010000c00303003d
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 472307287
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03203c800e0004c010000c00303003d
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 475507287
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03203c800e0004c010000c00303003d
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 478707287
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00c03203c800e0004c010000c00303003d
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 494707287
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300c03203c803e0004c010000c00303003d
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 501107287
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004f0c00040c00000c003c00c0c
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0c0f23c0403d00c803e
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 504307287
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf013c300013004cc00000c003c00c0c
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c300fb003cc0c33200f433d00c80f2
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 507507287
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03203c803e0004c010000c00303003d
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 510707287
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc040013004c0c0000c003c00f0c
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f303030c03e00f403203cb003
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 533107287
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7cc03030f0c0c00f000000c00f003f00
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c0cec00f30330c8f3230f4f3d00c80f2
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 536307287
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04c0c3c300013c03f000000c00f003cc0
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c0cec00f30330c8f3230f4f3d00c80f2
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 539507287
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x100f7cc03030f0c3c03f000000c00f000cc0
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30c0f2033b00330c83320cf4f3d00c8f32
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 542707287
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4c0c3c300013c03f000000c00f003cc0
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f0030c0f3033cc80f23cf403230c80ce
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 565107287
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x4301ff00c0c3c33f00f303c000000c003c003c0
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3cf0c0fec00f30330c8f3230f4f3d00c80f2
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 568307287
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x10f04c0c3f03fc03c33f003303c000000c003c03cc0
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3cf0f00303c80fecc0cc320cc8f3d30f433d00c8f32
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 574707287
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x100f4c0c3f03fc03c33f003303c000000c003c03cc0
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0f30303fb003c30c3323cc80320cf4f3d30c80f2
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 1857907287
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc03000403d0000c003030032
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 3137907287
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc03000403d0000c003030032
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 4417907287
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc03000403d0000c003030032
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 8257907287
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc03000403d0000c003030032
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 9537907287
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc03000403d0000c003030032
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 10817907287
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f2c00cc03000403d0000c003030032
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 14657907287
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2c00cc03000403d0000c003030032
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 21057907287
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04f0c00040c00000c003c00c0c
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf03c30cc0300c80f2c00f303
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 22337907287
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3c300010304cc00000c003c00c0c
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0cf03c30f00300c833203c8c03
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 23617907287
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0f2c00cc03000403d0000c003030032
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 705907287
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf7f00c00004300c000003000cc000f00c
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cff0f2300cc30f2f00f40032003c8f0f2
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 789107287
noncomputable def c332tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cfc0000cc030300cc00c000003000f000f00
noncomputable def c332tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3c04cc100f70013007f0ccc30f0c0007c01
noncomputable def c332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c332tll c332tlr
noncomputable def c332trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e33cbcf2003bc3203cb0323cf403230cb0f2
noncomputable def c332trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3c0cc333ccccccef3380ce0c3b30ec338033
noncomputable def c332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c332trl c332trr
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c332t⟩
theorem c332tll_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tll.values = true := by
  decide +kernel
theorem c332tlr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tlr.values = true := by
  decide +kernel
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c332tll c332tlr (by decide +kernel) c332tll_closed c332tlr_closed
theorem c332trl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trl.values = true := by
  decide +kernel
theorem c332trr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332trr.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c332trl c332trr (by decide +kernel) c332trl_closed c332trr_closed
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 792307287
noncomputable def c333tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1c007c0c3c33f0c3c03f000000c00f000c0c
noncomputable def c333tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf403dc0f4c3d3c07f01f004301cc04cc1
noncomputable def c333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c333tll c333tlr
noncomputable def c333trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf200380f2c3c8cf2c0c8c323cf7f3d00cbc32
noncomputable def c333trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccccef33b033cc380ce303bc0e0c3b0ce
noncomputable def c333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c333trl c333trr
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c333t⟩
theorem c333tll_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tll.values = true := by
  decide +kernel
theorem c333tlr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tlr.values = true := by
  decide +kernel
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c333tll c333tlr (by decide +kernel) c333tll_closed c333tlr_closed
theorem c333trl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333trl.values = true := by
  decide +kernel
theorem c333trr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333trr.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c333trl c333trr (by decide +kernel) c333trl_closed c333trr_closed
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 795507287
noncomputable def c334tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300013033c0c3c33f003303c000000c003c03cc0
noncomputable def c334tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf40320cf733d3cf703d30f4cc13004f0100f7c3d
noncomputable def c334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c334tll c334tlr
noncomputable def c334trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00ec3c8cf2f3c8f32fcc833230cbc32ccc80f2
noncomputable def c334trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcccf0f3333bccec0cff0e033b30ef03830e3c3b0ce
noncomputable def c334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c334trl c334trr
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c334t⟩
theorem c334tll_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tll.values = true := by
  decide +kernel
theorem c334tlr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tlr.values = true := by
  decide +kernel
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c334tll c334tlr (by decide +kernel) c334tll_closed c334tlr_closed
theorem c334trl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334trl.values = true := by
  decide +kernel
theorem c334trr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334trr.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c334trl c334trr (by decide +kernel) c334trl_closed c334trr_closed
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 821107287
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf40f3d000f40001cc007303d0cc303fc00c03030c00000030000cf003f0c
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f333fccc03330ff8cffe303cc0cf2300f80032ccff73ffd003c8c0fe
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 824307287
noncomputable def c336tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330010cc303f0c000043cc00000030000c300300c
noncomputable def c336tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fd00cf7333dcfcf4003d0330433c10ff07303d
noncomputable def c336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c336tll c336tlr
noncomputable def c336trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3e033c8c03e00cf80332ccff73ffd000c800f2
noncomputable def c336trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fccccf330fccc033333f8c3fe33ff8c0f3
noncomputable def c336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c336trl c336trr
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c336t⟩
theorem c336tll_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tll.values = true := by
  decide +kernel
theorem c336tlr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tlr.values = true := by
  decide +kernel
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c336tll c336tlr (by decide +kernel) c336tll_closed c336tlr_closed
theorem c336trl_closed : every (GhostNGram.checkLocal c336M c336S 2) c336trl.values = true := by
  decide +kernel
theorem c336trr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336trr.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 2) c336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c336trl c336trr (by decide +kernel) c336trl_closed c336trr_closed
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 2) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 827507287
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf40001cc004f00c0000030000c033f00c
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cfc03e300cff0f2003c830f23c3c8c03e
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 853107287
noncomputable def c338tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc030c0cfc03cc00030300cc00c000003000f000f00
noncomputable def c338tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3df00403dc0f4001c004f0c0c3330cfc30c01
noncomputable def c338tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c338tll c338tlr
noncomputable def c338trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00ec3c8cf2f3cbc323ccb032fcf403230c80f2
noncomputable def c338trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3c0cc333ccccccef3380cef038f0ec338033
noncomputable def c338tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c338trl c338trr
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338tll_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tll.values = true := by
  decide +kernel
theorem c338tlr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tlr.values = true := by
  decide +kernel
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c338tll c338tlr (by decide +kernel) c338tll_closed c338tlr_closed
theorem c338trl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338trl.values = true := by
  decide +kernel
theorem c338trr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338trr.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c338trl c338trr (by decide +kernel) c338trl_closed c338trr_closed
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 856307287
noncomputable def c339tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c0004c0cf030f0c3c03f000000c00f003cc0
noncomputable def c339tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf403dc0f4c3dcc04f013007c010c07f01
noncomputable def c339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c339tll c339tlr
noncomputable def c339trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8f3203cb0f2c0c8c323cf7f3d00cbc32
noncomputable def c339trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccccef33b0333c380cec038c0ef03b0ce
noncomputable def c339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c339trl c339trr
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c339t⟩
theorem c339tll_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tll.values = true := by
  decide +kernel
theorem c339tlr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tlr.values = true := by
  decide +kernel
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c339tll c339tlr (by decide +kernel) c339tll_closed c339tlr_closed
theorem c339trl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trl.values = true := by
  decide +kernel
theorem c339trr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trr.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c339trl c339trr (by decide +kernel) c339trl_closed c339trr_closed
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part029

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part029
noncomputable def c340M : Machine 4 := unpackMachine4 859507287
noncomputable def c340tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300013033c0c3c33f003303c000000c003c03cc0
noncomputable def c340tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8f3dfcf4032f0f433d00f703d30f733d
noncomputable def c340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c340tll c340tlr
noncomputable def c340trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e3038cf2f3c800efcc80f20ccb3323ccb0f2
noncomputable def c340trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333c3ccccef33b033fc380ce0c3b30e3c3b0ce
noncomputable def c340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c340trl c340trr
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c340t⟩
theorem c340tll_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tll.values = true := by
  decide +kernel
theorem c340tlr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tlr.values = true := by
  decide +kernel
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c340tll c340tlr (by decide +kernel) c340tll_closed c340tlr_closed
theorem c340trl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340trl.values = true := by
  decide +kernel
theorem c340trr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340trr.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c340trl c340trr (by decide +kernel) c340trl_closed c340trr_closed
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 862707287
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33032003cb303d000f4303d000c8f00cfc030f0000000030000c0300001
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccff33300ccc3333ccccfc0ce300cc00ce3c3cbf0f23033bc033
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 1025907287
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc0f20cf4032c0cc0013030f0c33000003000f003f0003d
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 1093107287
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3013030f0c00040c00000c003c003c0
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cc0f23f0403d00c830e
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 1096307287
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04f0c00040c13300fc00000c003c00c0c
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f30cc80f200f433d00c830e
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 1099507287
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc03203c830e0004cc10000c00303003d
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 1102707287
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13f04f0c0004cc13300fc00000c003c00c0c
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf33303cf0f303c830e0cf40320ccb033
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 1109107287
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc30e00c80f2c0ccfc10004cc130300003000f003c3003d
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 1112307287
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc30e00c80f2c0ccfc10004cc130300003000f003c3003d
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 1115507287
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc30e00c80f2c0ccfc10004cc130300003000f003c3003d
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 1118707287
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc13f04f0c00040c13300fc00000c003c00c0c
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f303c830e0cf40320cc8033
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 1125107287
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13030f0c0004cc00000c003c00fc0
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cc0f200f433d00c833e
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 1128307287
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc03203c833e0004cc10000c00303003d
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 1131507287
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccf3efcfbcf203c8cf20cf803d3307cc1f0300003000c0c0004032
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 1141107287
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc13c300010c040c00000c003c00c0c
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cc33e00f403203cb033
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 1144307287
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0c00040c13300fc00000c003c00c0c
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f30cc80f200f433d00c833e
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 1147507287
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf333c3cc33e00c80f2c0ccfc10004cc130300003000f003c3003d
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 1150707287
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13f04f0c0004cc13300fc00000c003c00c0c
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf33303cf0f303c833e0cf40320ccb033
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 2497907287
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cf03cb03333cc00100f4c0c0000c000330032
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 3777907287
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ccfc03030cc3c330300c000003000cc000f00c
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032303f7c0fd000cbc03dc0004003d300f400fd
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0330cfc8f3f2fcfcbf0f2003c830f23c3c803f2
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf00f3c33cf3cf3cc00f0c3ccf0f3fc3cfc00f
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 8897907287
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4f0c0004f000000c000c00c0c
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f303cb033cccccf3
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 10177907287
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40010c04c0c0000c003c00f0c
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3f33fcf0f303cb033cccccf3
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 11457907287
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f0c000403d3300fc00000c003c00c0c
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cf3f33fcf3330cc80f2c0cf0f3
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 15297907287
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00f40032000f7f0cc00004c03d0c330f00cfc03330000000030000c030f0cc
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff00ffcc03ff00fc33ff3c3cfc0330c3cff0f20c3c8f0f2300cff0f3
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 21697907287
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3c300010c043c00000c003c00c0c
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcf0f303cb033cccccf3
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 22977907287
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f0c00043c13300fc00000c003c00c0c
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf3cfccff3c0cf33300c833203cb0f3
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 110707367
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e300c03d00c80f2303000100030003000c01
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 238707367
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8c032000f4c03df00f4f00cfc03330000000030000c0300001
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf003fc00cf03efc0f83003fc3c8003e003c830f23c3c8303e
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 16661107387
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cfc03cc030303000000c00f000f00
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cc80f2033803200f4c3d3cf4c32
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 16693107387
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c303c0ff00c0c3c03f000000c00f003cc0
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3203c80fe3cf40320c0403d30f4c32
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 18113907387
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8c032000f4c03df00f4f00cfc03330000000030000c0300001
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03ffc0fff003000fc303ffc3c83003003c830f23c3c8f003
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 1294707427
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce003cc3d00c80f230f00010000c00f00003d
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 7694707427
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce003cc3d00c80f230f00010000c00f00003d
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 8974707427
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce003cc3d00c80f230f00010000c00f00003d
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 20494707427
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0303cc030f0f000000c00f003f00
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03c80ce00fcf3d0c0403d30f4032
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 21774707427
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0f2033803f3cf403200f4c3d0cf4332
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 94707427
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0303cc030f0f000000c00f003f00
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0f20338f3d0c0403d30f4032
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 158707427
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030cc80f20338f3d00f4c3d0cf4032
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 222707427
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0cc3d00c80f230f00010000c00f00003d
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 414707427
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0f20338f3d00f4c3d00c8f3cf300c3c3c000003003c00fc00001
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 478707427
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0f20338f3d00f4c3d00c8f3cf300c3c3c000003003c00fc00001
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 542707427
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0f20338f3d00f4c3d00c8f3cf300c3c3c000003003c00fc00001
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 606707427
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3cc030f0f000000c00f003f00
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0ce000c03200f4c3d3cf40f2
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 734707427
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f20338f3d00f4c3d0cf4032
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 798707427
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc013c04c3c3cf00013c03f000000c00f003cc0
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc30e033803300c80f200f4c3d3cf400e
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1054707427
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c0303cc030f0f000000c00f003f00
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0f20338f3d0c0403d30f4032
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 1118707427
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330cc80f20338f3d00f4c3d0cf4032
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 1182707427
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0f20338f3d00f4c3d00c8f3cf300c3c3c000003003c00fc00001
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 1246707427
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf303fc030f0f000000c00f003f00
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3033833303cc03200f4c3d3cf40f2
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 126707427
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c330f403203c80fc0007c000000c0030f003d
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 254707427
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cc3d00c80f230f00010000c00f00003d
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 446707427
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfc03cc0ff003000000c00f000f00
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f8f3d000403d30f4032
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 510707427
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf303fc030f0f000000c00f003f00
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f8f3d0c0403d30f4032
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 574707427
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cc03f03fc03c03f000000c00f000cc0
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c33203c80fe0cf4f3d000403d30f4032
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 638707427
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf303fc030f0f000000c00f003f00
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303f80030c0c03200f4c3d3cf40f2
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 830707427
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83f303c8ffd00c80fe30f400100f7c000000c0030f0cfd
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1086707427
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3003c0ff00f000000c00f003f00
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300c80f203f8c3d000430100f4f3d
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1150707427
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c3cf3cc03f03fc03c03f000000c00f000cc0
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc33203c80fe0cf4f3d0f0403d30f4032
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1278707427
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0fccc3d00c80f230f00010000c00f00003d
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 142707447
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf4c03dc0004f001fc004f03cfc0f330000000030000c0f00001
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000fc0030c038f00efc03830f23c3cbc032000c8c032003cbf0f2
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 206707447
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc8c03df00f4003d3c007f001c00f400013c0f3f03c0c0f000000c0033000cc0f30001
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000ff00e3000f300efc3c8300e3c03b30f2f03c830f2c03c8c032f00c800f2303c8f0f2
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 398707447
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c03203c8c0e0007c010000c0030f003d
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 462707447
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00c00e00c80f23038c01f004c3c0000c00000403d
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 718707447
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d300f400013c007f0010c0f0f03c000003000cc003f03c
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00ccf00efc038c0333c3cbf0f2000c800f20c3c8300e
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 1038707447
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f01f304f3c0007c013300fc00000c003c00c3c
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f303c8c0e00f433d00c8f0e
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 1102707447
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04fc13307c01fc07cc13cf0fc030f0f000000c003300001
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cf033cccf0f30c380f2303803200f433d0cc8f0e
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 1310707447
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c8c0e0007c010000c0030f003d
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 2590707447
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c8c0e0007c010000c0030f003d
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 3870707447
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c8c0e0007c010000c0030f003d
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 7710707447
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c8c0e0007c010000c0030f003d
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 8990707447
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c8c0e0007c010000c0030f003d
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 10270707447
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c03203c8c0e0007c010000c0030f003d
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 14110707447
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03203c8c0e0007c010000c0030f003d
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 20510707447
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf004f3c00040c00000c003c00c3c
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e3c38032fc07cc100f40f2
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 21790707447
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f013cf0001f004cc00000c003c00c3c
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c8c0e3c38032f30403d0cf4332
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 23070707447
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03203c8c0e0007c010000c0030f003d
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 110707447
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0f8c0300f803203c8c3ef0040013004c00000300030f003d
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 238707447
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00f4f001fc004003d0c0f3f03c000003000cc0000001
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0033c0fbf03e3c00ff0f2f00c800f23c3c8303e
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3f00), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 2622707447
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03203c8c3e0007c010000c0030f003d
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 7742707447
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3e3cf8032f30403d03cbc013cf00013c00000300030030f3f01
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 9022707447
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3e3cf8032f30403d03c83010007c0130f00003000f003cf3f01
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 10302707447
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f013cf0001f004cc00000c003c00c3c
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e3cf833200f433d00c80f2
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 14142707447
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03203c8c3e0007c010000c0030f003d
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 16702707447
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03203c8c3e0007c010000c0030f003d
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 20542707447
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3013cf0001f0043c00000c003c00c3c
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e3cf8032f307fc100f40f2
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 21822707447
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc04f3c0007c013300fc00000c003c00c3c
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f230f8f3e0cf40320f07fc100f4332
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 23102707447
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d0007c0100f4cfc0000c0030f0ffc
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f8ffe03fc3f2fff403203c8c3e
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 1294707467
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f403200f703d30f7c3c0007c000000c0030f3001
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fc338ccef338cf2f3c80f230cbc32c3c80ce
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 1) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 7694707467
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fcce003c0cef0c80f2333bc3d00f4c3d30f00003003c000004032
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 20494707467
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f430100f7f3cf0f0f3c0007cc00300cc03c000003003c00fc00c3c
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33ff3380ce333803f03cbc32fccbf3d0cf4f3d00cbcf2
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 1310707467
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0f00001ff303f0c003300303cfcc03fc000cc03f0000000030000f00000c0
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf338030f003c8fc323ccc830ce3c0c8f33d000c80c3d000f4f03d3f0f40c32
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 2590707467
noncomputable def c431tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5c56002233171580028cc3c56002233000380027100000000040171580001003c560001020f1580028cc
noncomputable def c431tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c56e9ba331715a26e8cc000ee9ba330003a26e8cc000e29ba330f158a6e8cc5c5629ba330f15a26e8cc
noncomputable def c431tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939845836) c431tlll c431tllr
noncomputable def c431tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13a67571ccdd37580000000880400ccdd37583c72014dd6171c80537580032044dd60f1ccdd3758
noncomputable def c431tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e229ba794f1a4dd3b315c69374ecc400a0113b3101e200226b4f1a0053b315c68014ecc400a4dd3b31
noncomputable def c431tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385988561325) c431tlrl c431tlrr
noncomputable def c431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586380597452) c431tll c431tlr
noncomputable def c431trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ae2000162800009d33820001374ce0a2b8ba6e9e5000089ba7940003a6e9e501e2e9ba7940000044382
noncomputable def c431trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c56014d918078cdd35ba8ae3374d6e807881135ba01e200096e807880535ba8ae2014d6ea2b881135ba
noncomputable def c431trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385988552098) c431trll c431trlr
noncomputable def c431trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8ae2e9b28be2b88a6ca2f01e2e9b28bc0003a6ca1f8ae2e9db348000226ca1f01e229b28bc0003a76cd28ae229db3480002276cd25c57374d9180038113646000f374d918f15cdd364601e229db348078ba76cd2
noncomputable def c431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586319668806) c431trl c431trr
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385999489509) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26e9811300a6e9b91370a6e009c00200010000), (unpackWindows 6 3 5 0x22b880f15c5678ac0038000), c431t⟩
theorem c431tlll_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tlll.values = true := by
  decide +kernel
theorem c431tllr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tllr.values = true := by
  decide +kernel
theorem c431tll_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939845836) c431tlll c431tllr (by decide +kernel) c431tlll_closed c431tllr_closed
theorem c431tlrl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tlrl.values = true := by
  decide +kernel
theorem c431tlrr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tlrr.values = true := by
  decide +kernel
theorem c431tlr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385988561325) c431tlrl c431tlrr (by decide +kernel) c431tlrl_closed c431tlrr_closed
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586380597452) c431tll c431tlr (by decide +kernel) c431tll_closed c431tlr_closed
theorem c431trll_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trll.values = true := by
  decide +kernel
theorem c431trlr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trlr.values = true := by
  decide +kernel
theorem c431trl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385988552098) c431trll c431trlr (by decide +kernel) c431trll_closed c431trlr_closed
theorem c431trr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431trr.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586319668806) c431trl c431trr (by decide +kernel) c431trl_closed c431trr_closed
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385999489509) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 3870707467
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc338030f000c8f032003c80001000f7f0000000030000c0f0f03d
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 7710707467
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f00001fc303fcc00c0f03c00ff003f00000000300003003f300
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cce00c3cf332003c830ce000c8f0323c0f4fc3d3ccf4fc32
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 8990707467
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x40c01ff300303c0f0f3fc00fcc03f0000000030000f003f0c0
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cce00c3cf332003c830ce000c8f0323c0f4fc3d3ccf4fc32
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 10270707467
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x1000f4303cfc303fcc00f0f3fc000cc03f0000000030000f003f300
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf338030f3ccc800f20c338f032030c8f33d030f4fc3d000c8fc32
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 14110707467
noncomputable def c436tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3c560022330f1580028cc5c56000a330f1ae6d9b305c6b3b66cc000ae6d9b305c6b9b66cc000aced9b305c6a014ecc000a8113b30000e0009c4000000001005c560000400f1580004083c6a014ecc0f1aced9b30
noncomputable def c436tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8ae229db35407880089ad01e229db354000004e99d5c576cda39000000022018ae2000a6b4003db368e43c5689da391715a2768e45c5629da390003804e8cc000e29da390f158a768e4000e89da390f15db368e4
noncomputable def c436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586319362252) c436tll c436tlr
noncomputable def c436trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5c573b65918003ced96463c573b65919715805364601e200096e8f158053646000e044d91a2b8800058a00013b64e0800066d938200000110e080005b36cd501e36cdb3562b8db36cd50000274ce0a2b880005a2
noncomputable def c436trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8ae36cb2abe2b88a6caaf01e36cb2abc0005b2ca9f8ae39b65768000226ca9f01e229b2abe2b8ced95da8ae2044d768078ced95da8ae2014d768f15e6d96465c579b6591807880535da01e2044d768078e6d95da
noncomputable def c436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047369286) c436trl c436trr
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36138197) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19b6676cdb3644ec29d80898053009c00200010000), (unpackWindows 6 3 5 0x22b880f15c5678ac0038000), c436t⟩
theorem c436tll_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tll.values = true := by
  decide +kernel
theorem c436tlr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tlr.values = true := by
  decide +kernel
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586319362252) c436tll c436tlr (by decide +kernel) c436tll_closed c436tlr_closed
theorem c436trl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trl.values = true := by
  decide +kernel
theorem c436trr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trr.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047369286) c436trl c436trr (by decide +kernel) c436trl_closed c436trr_closed
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36138197) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 16670707467
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8f032000f4f03dfc0f4f03cfc0f3f0000000030000c0f00001
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff0ce00cfc333ffc3c830ce003c830f23c3c8f0ce
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 20510707467
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x403010c0f00cc0ff3003c3cfcc03fc000cc03f0000000030000f003f0c0
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cce00cfc00f23f0c8f3320c33800323c0c8fc3d3c0f40c3d3ccf40c32
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 21790707467
noncomputable def c439tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1c00925570000739b4955c0001cd611557000076204555c0001e0811557000075ce6d2102df7400025570754b000008080000000000801d54b000002000001c00024840b7dd0002155c
noncomputable def c439tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d50002172d1d52d739b35f400000024971d00000e6d25c75f7550000972d00000d6115c7400006204571d1d52c85ce7db000000000840100001739b100400008204571d
noncomputable def c439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128965141569388) c439tll c439tlr
noncomputable def c439trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x755b358811801d53588204600754e6cd60b952df0025dd3a54b7c021774e800006d25c7027dd5400002c2800008115c70200000e6c41c0800006115c7020000024971c09f75500000b22
noncomputable def c439trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x78208115754b7c25ce6ddc00076cd611570001cd620455c0007620811572df740097395800070085ce56007560820811801d500008b4a00755739b2d28000021739b1f
noncomputable def c439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2015984361542) c439trl c439trr
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2164482) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 6 0x82081882035881739b6cd6002170025ce6d20024a081162044d6112173825ce39b340008000080000), (unpackWindows 7 3 6 0x152df2df75f75500754754b0001c0000), c439t⟩
theorem c439tll_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tll.values = true := by
  decide +kernel
theorem c439tlr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tlr.values = true := by
  decide +kernel
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128965141569388) c439tll c439tlr (by decide +kernel) c439tll_closed c439tlr_closed
theorem c439trl_closed : every (GhostNGram.checkLocal c439M c439S 2) c439trl.values = true := by
  decide +kernel
theorem c439trr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439trr.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 2) c439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2015984361542) c439trl c439trr (by decide +kernel) c439trl_closed c439trr_closed
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2164482) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 23070707467
noncomputable def c440tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f9b8a6ccd4000e89b33500038a6ccd4be6e0022330003804e8cc3e6e29b3350f9b80028ccbe6e000a330f15800040800000000402f158000100000e0009c40f9b80088cc
noncomputable def c440tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13654e08000559538201e200226b400000443820000274ce0800000022010000013a674f9bb2accd4be6e89b3350003b2accd4be6ecab335337880029ad
noncomputable def c440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072569961684) c440tll c440tlr
noncomputable def c440trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e6e014d91af9b805364601f35656ecb37cd595bb201e200096eb37c8113bb201f33656ecb37c8053bb2cde2000168807c8053bb201f2044eecb37ccd95bb2
noncomputable def c440trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f2cab2b7f37cb2acadf0000cab2a7c07c8a6cadfcdf229b2b7cf9bd595666be6f565599af9bcd95666000f3655998f9bcd95666000f5655998000226ca9f
noncomputable def c440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940652102) c440trl c440trr
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3537039787402) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x156566ca811300a60139956226c14d800200010000), (unpackWindows 8 3 5 0xcdf203e6f9b9f37cde203c40038000), c440t⟩
theorem c440tll_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tll.values = true := by
  decide +kernel
theorem c440tlr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tlr.values = true := by
  decide +kernel
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072569961684) c440tll c440tlr (by decide +kernel) c440tll_closed c440tlr_closed
theorem c440trl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trl.values = true := by
  decide +kernel
theorem c440trr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440trr.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940652102) c440trl c440trr (by decide +kernel) c440trl_closed c440trr_closed
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3537039787402) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 21806707467
noncomputable def c441tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f40001000f4f03d0c0f033fc000003000fc0003ffc
noncomputable def c441tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf23fff400323c0c80ffd00ff433fd3cff43ffd
noncomputable def c441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c441tll c441tlr
noncomputable def c441trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03f03ff83ffe3fff833fe0c3f8f0fe00ff8f3fe
noncomputable def c441trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffffcffc3fff3fffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c441trl c441trr
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c441t⟩
theorem c441tll_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tll.values = true := by
  decide +kernel
theorem c441tlr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tlr.values = true := by
  decide +kernel
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c441tll c441tlr (by decide +kernel) c441tll_closed c441tlr_closed
theorem c441trl_closed : every (GhostNGram.checkLocal c441M c441S 2) c441trl.values = true := by
  decide +kernel
theorem c441trr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441trr.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 2) c441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c441trl c441trr (by decide +kernel) c441trl_closed c441trr_closed
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 2622707467
noncomputable def c442tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x430fc3c3f3f0fc0c0f0f03c000003000fc003f03c
noncomputable def c442tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf032303f7c0fd000cbf03d300f7c03d3c0f400fd
noncomputable def c442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c442tll c442tlr
noncomputable def c442trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f8f3f2fcfc8f03efc3c803f2003c830f23c3c833f2
noncomputable def c442trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf00f3c33cf3cf3cf0cf3c3fbf0fe0c33ff0cf
noncomputable def c442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c442trl c442trr
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c442t⟩
theorem c442tll_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tll.values = true := by
  decide +kernel
theorem c442tlr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tlr.values = true := by
  decide +kernel
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c442tll c442tlr (by decide +kernel) c442tll_closed c442tlr_closed
theorem c442trl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trl.values = true := by
  decide +kernel
theorem c442trr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442trr.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c442trl c442trr (by decide +kernel) c442trl_closed c442trr_closed
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 7742707467
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x40c01fcf00303c0f0f3fc0003c03f0000000030000f003ff00
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfe00f3cff32003c830fe000c8f0323c0f4fc3d3fcf4fc32
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 2) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 9022707467
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf01000f43c3cfcf00303c00007fc000fc03f0000000030000f003ff00
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f803cf3fcc800f20c3f8f032030c8ff3d030f4fc3d000c8fc32
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 14142707467
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0f40032000f7f0fc00004f03d0c3f0f03cfc0f3f0000000030000c0f0f0fc
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff00ffcf0fffc3fc33fffc3f830fe3c3f8f03efc0c800f2fc0f830ff
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 16702707467
noncomputable def c446t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f803ff000c8f032003c80001000f7f0000000030000c0f0f03d
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c446t⟩
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  decide +kernel
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 20542707467
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x40f010c0f00fc0fff003c3cffc03fc000fc03f0000000030000f003f3c0
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfe00ffc00f23f0c8ff320c3f800323c0c8fc3d3c0f40c3d3fcf40c32
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 21822707467
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e60022ab4079d72faad00000142a740000002201000156dc80400036f0a9d3cd68ab777000380509d4000edbc2750003800281000000000400f358000408000f56de040f35beadddc
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf35a2b97ef3cd6fae5fbc00022adb9f000e0455b38003e5f56ce0000fab6e7e6bde5f5cb601e600097080005e153820000db90e080000a153829af604572d8079d5b75c2
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 279426) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x3eb9457356df2fa81156de00142b97bead455a00200010000), (unpackWindows 4 3 5 0x1e679ac0038000), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 279426) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 85107487
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3007c3c000403c00030003000c3c
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0e300c00e00f403203c8c0e
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 88307487
noncomputable def c450tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333c3cf0c3cc30303cf0f33003c00c000003000f003f00
noncomputable def c450tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfc0403dc0f4301cc04c010007001f004f01
noncomputable def c450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c450tll c450tlr
noncomputable def c450trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c800e03cb0f233cb03230cbf3dccf4f3d00cbc32
noncomputable def c450trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00cf03fc0cccef3380ce303bc0ec338c03
noncomputable def c450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c450trl c450trr
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c450t⟩
theorem c450tll_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tll.values = true := by
  decide +kernel
theorem c450tlr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tlr.values = true := by
  decide +kernel
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c450tll c450tlr (by decide +kernel) c450tll_closed c450tlr_closed
theorem c450trl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450trl.values = true := by
  decide +kernel
theorem c450trr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450trr.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c450trl c450trr (by decide +kernel) c450trl_closed c450trr_closed
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 91507487
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc03003803203c8c0ef0040013004c00000300030f003d
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 110707487
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0f8c0300f803203c8c3ef0040013004c00000300030f003d
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 149107487
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cfc03cc030f03000000c00f000f00
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dc30403dc0f70013cf3f3c0007301
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f0c8f32fcc8032ccf4f3dfcf4c32
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fccef3c80ce333bc03
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 152307487
noncomputable def c454tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf300c3cf0f0f000000c00f003f00
noncomputable def c454tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403dc0f730100070010c070c1
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c454tll c454tlr
noncomputable def c454trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3230cbc323ccbf3d0cf733d3cf4032
noncomputable def c454trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0ccce33cbcf2033bcce
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c454t⟩
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tll.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tlr.values = true := by
  decide +kernel
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trl.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454trr.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 155507487
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3cc030f3c3c3c03f000000c00f000cc0
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf7c3d0cf733d00f703dc007301c304c3d
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380f233cbcf20cc8f3200c8c32f0cbf32
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fccef00ff03fc380cef03830e3c38cce
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 193907487
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f003fc3c8f003003c80032f00c8f0f2000f7f03c0000730000000030000c0f3c03d
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3f00), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 469107487
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0c0f23cf4032033803d3cf00013c00000300030030f0c3d
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 472307487
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0c0f23cf4032033803d000430130f00003000f003cf0c3d
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 475507487
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3cf000100f4cc00000c003c00c3c
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0f23cf40320cc80ce
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 478707487
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30c303fc0c0ce00c80f2f00cc3d000403d30f00003000f003cf0f3d
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 501107487
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cf00010c043c00000c003c00c3c
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff03f30c0fe3cf403203cbc03
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 504307487
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3c00043c13300fc00000c003c00c3c
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc30cc80f20cf4f3d00c80fe
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 510707487
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d000430100f4c3c0000c003c00f3c
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc30f0fc0300c80f203fbf03
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 533107487
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0303c800e303800100f403c0000c0030f0032
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 536307487
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0300c80f230380010000c0030f003d
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 539507487
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0f20038c0e000403d0000c0030f0032
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part029

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part029
noncomputable def c467M : Machine 4 := unpackMachine4 4417907487
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03d000c80001000f4c03d0c0f0f03c000003000cc003f03c
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03ff0030c03cf00f3c3cbf0f2f00c800f20c3c8f003
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 8257907487
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f03c8c03f00c00100f403c0000c0030f0032
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 9537907487
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00c80f2f00c0010000c0030f003d
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 21057907487
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203cbc0303f00010000c0030f003d
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 725107487
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c000433c30f3c3c3cf0f00fc03c000000c000c03cc0
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfc33333bccefccc03203c8f3d30f7c3dfcf40ce
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 728307487
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30100f7f3cf0f0f3c0007f00f303c000000c003c00c3c
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccfcf3333bccef0cc03203c8f3df0f433dfcf40ce
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 731507487
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4c3df0f40013cf3f3c00f4c3c3303cc03c000003003c00fc03c3c
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fcccccefc380cef33830e303bc0e03cbf3d00c83320038f0e
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 789107487
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33303803203cbc0ef007c3c000403c0000c0030f003d
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 792307487
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f433d00f7f01f304c3df004f3c0004f000000c0030f0301
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33f3cfcce0338ccef0cfc0e3c380f2fcf4032303bf0e
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 795507487
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03bc3303c800e303bc0100f4c3c0000c000004032
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 824307487
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f7f3fd03cf40fc1000f430fd00004303c0fcf033c00000030000ff03f001
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f33ffccfffe3cff80ffe3c0cc0cf23c0f80f32ffff40032003c803fe
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 853107487
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f403d30f7f3c0cf0f3c0004c3cfc03cc00c000003003c003c03c3c
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fccccf3f3380ce333bc33f0380f2f3cbc32fcf4032fccbf0e
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 856307487
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d0004f3cfcf030130f3f00f303c000000c003c03c3c
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cff33333bf0e033bccef3cbf3203c80323cf7f3df0cbc0e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 859507487
noncomputable def c480tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c480tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3dfcf000100f7c3d
noncomputable def c480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c480tll c480tlr
noncomputable def c480trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e30380f2f0c8332fccbcf2
noncomputable def c480trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccccce3c3bf0e033bcce
noncomputable def c480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c480trl c480trr
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c480t⟩
theorem c480tll_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tll.values = true := by
  decide +kernel
theorem c480tlr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tlr.values = true := by
  decide +kernel
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c480tll c480tlr (by decide +kernel) c480tll_closed c480tlr_closed
theorem c480trl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480trl.values = true := by
  decide +kernel
theorem c480trr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480trr.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c480trl c480trr (by decide +kernel) c480trl_closed c480trr_closed
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 4865907487
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf4f0fcfc3f000010c0f3f03c000003000cc00030fc
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f3c0cff0333c03cf0f2000cbc032003cbf0f2
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3f00), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 12545907487
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30100f4cfc3ff00010300c3c0000c003c00f3c
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0ff33cc0ff03cf0ffccfcf303c8033f0cc00f
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 25345907487
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40323ff00010c04c3c3cf0f000000c000f00cfc
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf3f0cff330fcff3f
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 1099507487
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3bc3303c800e033803d33f4c3c0000c000004032
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 1109107487
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4f3c0004f000000c000c00c3c
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cc3ce3ff403203cbc33
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 1112307487
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40010c04c3c0000c003c00f3c
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cc3ce3ff403203cbc33
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 1115507487
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4f3c000403d3300fc00000c003c00c3c
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cc0f23ff40320cc83ce
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 1118707487
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d0cf4f3c00040c13300fc00000c003c00c3c
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc333fccfcf303c83ce3ff40320ccbc33
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 1128307487
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03203c83fe000403d0000c0030f0cfd
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 1131507487
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd00c8c3df0f4cfd30f00010000c00f00003d
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3fe3ffbffe03f8cfe03c8c3ef0fbcfe
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 1141107487
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cf00010c043c00000c003c00c3c
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cc3fe3ff403203cbc33
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 1144307487
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4f3c00043c13300fc00000c003c00c3c
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf30cc80f233f4ffd00c83fe
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1150707487
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d0cf4f3c00043c13300fc00000c003c00c3c
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff33f3cc3f303c83fe3ff40320ccbc33
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 1173107487
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8f3c000403d3c00c3c0000c000c0033c
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcfc3333383ce3f3bf33
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1176307487
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccfce03c8ccef0cc33d000403d30f00003000f003cf0032
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 1179507487
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccfce0c38ccef0cc032000403d30f00003000f003cf00f2
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 8897907487
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8f3c000403d3c00c3c0000c000c0033c
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfffccccf0f3fcf3f0cff3333ccff3
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 10177907487
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333ff3303cbc33f3cc33d000403d30f00003000f003cf0032
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 21697907487
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03203cbc330ff00010000c0030f003d
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 16645107587
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380ff00c80f200380013004c00000300030f003d
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 18113907587
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c8003df00f400320c0f3f03c000003000cc0000001
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0fc00ff3c3fff0033c3cbf0f23c00c303f
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3f00), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 2) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 18305907587
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f2f00cc3f000403d0000c0030f0032
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 18945907587
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2000403d00c8cfc0000c0030f3cfc
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 110715447
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 117115447
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c03e0cf803d3c04cc100c8c010cf000103000003000f0000f0301
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 120315447
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf010cf00013004cc00000c003c0003c
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03e0cf8032330403d0cf4332
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 5185915467
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00300c8c32030c00100f7c000000c0000f0c3d
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 7745915467
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x403d3cf3c3c0cf3f3cf300f00fc03c000000c000c0003c
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf030ccf2f3c80cf3cc8c32f0cbf3df0f4f3d00cbf32
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 9025915467
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf4c3d000433cfcf030100f3f00f303c000000c003c03c3c
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf030ccf2f3c80cf3cc8c32f0cbf3d0cf4f3d00cbf32
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 11585915467
noncomputable def c510tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc000c0f3003000000c00f000f00
noncomputable def c510tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d30f7c3d3cf43010cf3f3c000403d
noncomputable def c510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c510tll c510tlr
noncomputable def c510trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3c80030c0ff3230cbc323cc8cf2
noncomputable def c510trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c510trl c510trr
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c510t⟩
theorem c510tll_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tll.values = true := by
  decide +kernel
theorem c510tlr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tlr.values = true := by
  decide +kernel
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c510tll c510tlr (by decide +kernel) c510tll_closed c510tlr_closed
theorem c510trl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510trl.values = true := by
  decide +kernel
theorem c510trr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510trr.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c510trl c510trr (by decide +kernel) c510trl_closed c510trr_closed
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 20545915467
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x103c04003c00f00f3c0030f0fc000fc00f0000000030000f000ff00
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff0f0c83f320030c00320c0c83c3d0c0f40c3d0fcf40c32
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 69115487
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c800e00f000100030003000c01
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 72315487
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c800e00f000100030003000c01
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 75515487
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c800e00f000100030003000c01
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 78715487
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300c800e000c0013004c00000300000f003d
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 85115487
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c800e00f000100030003000c01
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 88315487
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c800e00f000100030003000c01
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 91515487
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c800e00f000100030003000c01
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 94715487
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c0c300c800e000c0013004c00000300000f003d
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 101115487
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 104315487
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 110715487
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 117115487
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x10c004003c00300c0c0030f03c0030c00300000000c000330003300
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c00c3030f830030f00c0032030c8003d00c043301030f4003e
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 2 3 2 0xc0), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 120315487
noncomputable def c524tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0003c300f030c000000c0000c0003cc0
noncomputable def c524tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30730c10330400c1000043001cc00430c1
noncomputable def c524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49980) c524tll c524tlr
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf30c0cc30f30c30c3cc00c00c3cc30cc33e300f8033e00cc8003d00cf40032000f83003
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c524t⟩
theorem c524tll_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tll.values = true := by
  decide +kernel
theorem c524tlr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tlr.values = true := by
  decide +kernel
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49980) c524tll c524tlr (by decide +kernel) c524tll_closed c524tlr_closed
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 126715487
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03030c03d00c803e00f000100030003000c01
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 7915515207
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3004003d3c300fcc000004fc0000c00f0000000030000f000f300
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c003e030f800c30c0c83c320f0f4333d000c83332
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 9195515207
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d0c0f400013c300fcc000c04fc000cc00f0000000030000f000f300
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0ccf000f80c3e0030c0c320f0c800320f0f4333d0c0c83332
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 20715515207
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d0c0f4000100f00f3c003c04fc000fc00f0000000030000f000ff00
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff000f80c3e0030c0c320f0c800320f0f43f3d0c0c83f32
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 2 3 2 0xc0), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 24555515207
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbc3200c8c3200f803d30f7c000000c000007c3d
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffffe030c3fe33fbcfe3ff83c3
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 238715207
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330c30030c30c30c00c003e300fb3003000c8003d300f7300000000300000004c032
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 251515227
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e030c03d00c80f2303000100030003000c01
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 251515267
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8c032000f4c03df00f4f00cfc03330000000030000c0300001
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c3fc30fc03e0030c30c3fc3c8003e003c830f23c3c8c03e
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 251515287
noncomputable def c533tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300013c033f00c00004300c000003000cc003300c
noncomputable def c533tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f2300cbc032003c80032c00f4c03df00f70032
noncomputable def c533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c533tll c533tlr
noncomputable def c533trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03e000fb003e300f8f0f2f03c830f2cc3cbf0f2
noncomputable def c533trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c30c30f30c33c30cc0c3f000c00c3c030fc0c3
noncomputable def c533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c533trl c533trr
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c533t⟩
theorem c533tll_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tll.values = true := by
  decide +kernel
theorem c533tlr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tlr.values = true := by
  decide +kernel
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c533tll c533tlr (by decide +kernel) c533tll_closed c533tlr_closed
theorem c533trl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533trl.values = true := by
  decide +kernel
theorem c533trr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533trr.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c533trl c533trr (by decide +kernel) c533trl_closed c533trr_closed
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 251515487
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c8003df00f400320c0f3f03c000003000cc0000001
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c3fc00c00c33c30fc03e3c3cbf0f2000f8f003
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0x3f3c3f00), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 16952315207
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff030cc3230f83c303f403d30f7c000000c000004032
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 23297915267
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc8c032000f4c03df00f4f00cfc03330000000030000c0300001
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ff00fcf0c3fc30c003ffc3c800c3003c830f23c3c830c3
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 709115227
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03d00c800e303000100030003000c01
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 712315227
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03d00c800e303000100030003000c01
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 715515227
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03d00c800e303000100030003000c01
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 718715227
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d00c800e303000100030003000c01
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 725115227
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03d00c800e303000100030003000c01
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 728315227
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03d00c800e303000100030003000c01
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 731515227
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03d00c800e303000100030003000c01
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 734715227
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303cc03d00c800e303000100030003000c01
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 741115227
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03d00c803e303000100030003000c01
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 744315227
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03d00c803e303000100030003000c01
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 757115227
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30300c0c30330000030003000f00
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03200f8f010004c010c0403d
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 760315227
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc300cc0303330000030003000f00
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c833200f803d3004f01030433d
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 763515227
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc03d00c80f2303000100030003000c01
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 766715227
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc03d00c803e303000100030003000c01
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 8385915247
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7cc03030f0c0c00f000000c00f003f00
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc323cc80f330f4f3dcc070c100f4032
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 9665915247
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc004c0c3c300013c03f000000c00f003cc0
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc323cc80f330f4f3dcc070c100f4032
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 10945915247
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1c007cc03030f0c3c03f000000c00f000cc0
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033cc320cc8f320cf4f3dc30403d30f4032
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 21185915247
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x7001ff00c0c3c33f00f303c000000c003c003c0
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc03230c8f3200f4c3dcc070c1cf04f3d
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 22465915247
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x1c004c0c3f03fc03c33f003303c000000c003c03cc0
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fc33200c8c323cc8c3d0cf73c1c3043c100f4f3d
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 705915267
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf7f00c00004300c000003000cc000f00c
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f33c3cfc032f00f40032300c800f3
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 705915287
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf7f00c00004300c000003000cc000f00c
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f33c3cfc033f00f40032300cc00f3
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 8385915427
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c03203ccc3d000403d3cf4c3cfc03cc00c000003003c003c00f3c
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 9665915427
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c03203ccc3d0c0403d3cf4f3cf300c3c3c000003003c00fc00001
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 10945915427
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33203ccf3d00f4c3d0cf4032
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 21185915427
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3003c0ff00f000000c00f003f00
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03203ccc3d000430100f4f3d
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 22465915427
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cc03f03fc03c03f000000c00f000cc0
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0320cc80f330f433d00043c100f4f3d
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 709115447
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380f300f403200380013004c00000300030f3c01
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 715515447
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d300f400013c007f0010c0f0f03c000003000cc003f03c
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc00f30c3ccf0f30c038f00e000c8c032f00cbf00e
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 718715447
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3d300f400013c007f0010c0f0f03c000003000cc003f03c
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc00f30c3ccf0f3fc038c033000c8300e3c03bc033
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 725115447
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30380f300f40320038001300403c0000c0030f3c01
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 728315447
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f403230380010000c0030f3c01
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 731515447
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320038c0e0007c010000c0030f003d
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 8385915467
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c000433c30f3c3c3cf0f00fc03c000000c000c03cc0
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0f333cbcf2033c032f0c8f3d30f7c3dfcf7f32
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 9665915467
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30100f7f3cf0f0f3c0007f00f303c000000c003c00c3c
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3c80f3033c032f0c8f3df0f433dfcf7f32
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 12225915467
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cc0f300f000000c00f003f00
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf403d3cf3f3c0004c3d
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c571tll c571tlr
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf0ff03c30ffc3c00f0ccc0f3f3c8032f0cbf3200ccc0f
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 8385915487
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c000433c30f3c3c3cf0f00fc03c000000c000c03cc0
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcf303cccf3033c032f0ccf3d30f7c3dfcf7f33
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 9665915487
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30100f7f3cf0f0f3c0007f00f303c000000c003c00c3c
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf03cfcf3033c032f0ccf3df0f433dfcf7f33
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 21185915487
noncomputable def c574tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3003c0ff00f000000c00f003f00
noncomputable def c574tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4ffcfff3cfc3cf3f3c33f03fc
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c574tll c574tlr
noncomputable def c574trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300cbc33fcccf3d00f4c3df0f7f3d
noncomputable def c574trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffc0ffffcfc3ffcfccff
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c574t⟩
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tll.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tlr.values = true := by
  decide +kernel
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574trl.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574trr.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 22465915487
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cc03f03fc03c03f000000c00f000cc0
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf43c100f4c3d3ff3ffcfcf0cfcf3f0001
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3303cc0320ccbc330ff4ffdfcf4cfdf3f7ffd
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0fcfff3f0fccff
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 23809915227
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff00fc800f3000c8003d0c0f4303200004c00c0c33030000000300003c000c001
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 837115207
noncomputable def c577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320038c0e0004c010003000300003d
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  decide +kernel
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 8520315207
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc07cc000070010c00f000000c00f003f00
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0e3c380f300c8c3200f4c3d3cf4f32
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 21320315207
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc07301ff00001c007f00f303c000000c003c003c0
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fcf323038f0e3cf4032cf0403d30f4c32
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 843515207
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8c03df00f40001000003000cc000003d
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cc30f33c3cff00ef00c8300e3c03800f3
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 11086715207
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0cb333d000c8033d0c0f7303d0ccf400010f300fcc00c30000000c000f0003c300003d
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccf333ccc0f3033cc00cf300cc330eccc38300e0cccb3332cc03800f3
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 21326715207
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x260d00002aad000000004ea9d00000157b6da500000000022014e60d00abdb78ce60d00abdb78837cd00002a9d4e60d00053b780000900abdb400260d00053b784c1ab0000010000000000001006f9a7000001000000700002710ce60d00053b78
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x13900a7686e0273900a7686ece60d00002f4e0260d0000058a4e60d00002f4e000090004e856837cd000003824e730157b6db5ce730157b6db5ce73000a76db50273000a76db54e73000a76db502730157b6db50000000044382
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1305681030581) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x13914edbcc300130000026bb0000914edbcc30013000055eb700000af6db483cc1be0000068bcc1be00055eb7ce60d00055f76ce739157b686e0260d00055f7602739157b686ece73900a7686e00009157b686e4e739157b686e00000009d5483
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x4e73000abd6dbce73000abd6dbce730000536db02730000536db4e730000536db0013000abd6db4c1be000029d74e739af6dbcc3ce739af6dbcc300139af6dbcc34e73914edbcc3ce73914edbcc302739af6dbcc3cc1be000029d7
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 43126117743811) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1380131916965998) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0xabd157b600a7600055000530004e0000200000), (unpackWindows 15 4 5 0xcc1bece7394e7390273900139ce7304e7300273000130837cdce60d4e60d0260d0000900000), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 3) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 3) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 3) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1305681030581) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 3) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 3) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 3) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 43126117743811) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 3) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1380131916965998) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 22606715207
noncomputable def c583tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc0ccf00f3c0fcf00f000000003000cc00033c0
noncomputable def c583tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c1cc3043cc1cf30700013ff03ffc00000430c1
noncomputable def c583tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212928) c583tllll c583tlllr
noncomputable def c583tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfc1fcf040fc1c3f0733c130f07c3c10cf04f3c1
noncomputable def c583tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303dc00f4c03df00f7ffc10ff073fc13ff04003d
noncomputable def c583tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249793) c583tllrl c583tllrr
noncomputable def c583tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c583tlll c583tllr
noncomputable def c583tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fdcfcf4ff3dffcf7cf3d03cf70f3d33cf43f3d
noncomputable def c583tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffdfcff40ffdc3ff733fd30ff7c3fd0cff4f3fd
noncomputable def c583tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c583tlrll c583tlrlr
noncomputable def c583tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032c00c8c032f00cbfffd0fff73ffd3fff40032
noncomputable def c583tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300e3fccbff320c0383f32c3cc8cf32f3ccb3f32
noncomputable def c583tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c583tlrrl c583tlrrr
noncomputable def c583tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c583tlrl c583tlrr
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c583tll c583tlr
noncomputable def c583trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0e03c3b0f0e33c38c30efc038030ec0c3bc30e
noncomputable def c583trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ce0f33b3cce0cf3830cecfc38ff0effc3b30ce
noncomputable def c583trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c583trlll c583trllr
noncomputable def c583trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3300cfc033003ccffcefcf383fcecff3bffce
noncomputable def c583trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3033cf0cf3333ccf0f3f03cc30f3cc3cff0f3
noncomputable def c583trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c583trlrl c583trlrr
noncomputable def c583trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c583trll c583trlr
noncomputable def c583trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff330fcfc3f303fcc03f3cf3ccfcf3ff3cf03f3
noncomputable def c583trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ff300fccf3f003fcfff3f3fcc3ff3cffcffff3
noncomputable def c583trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c583trrll c583trrlr
noncomputable def c583trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcff0f3ff3cff3f3fcccfff03fc0cffc33ffccff
noncomputable def c583trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff0ffff3fff3fffccffff0ffc0fffc3fffcfff
noncomputable def c583trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50175) c583trrrl c583trrrr
noncomputable def c583trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c583trrl c583trrr
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c583t⟩
theorem c583tllll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tllll.values = true := by
  decide +kernel
theorem c583tlllr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlllr.values = true := by
  decide +kernel
theorem c583tlll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212928) c583tllll c583tlllr (by decide +kernel) c583tllll_closed c583tlllr_closed
theorem c583tllrl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tllrl.values = true := by
  decide +kernel
theorem c583tllrr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tllrr.values = true := by
  decide +kernel
theorem c583tllr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249793) c583tllrl c583tllrr (by decide +kernel) c583tllrl_closed c583tllrr_closed
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c583tlll c583tllr (by decide +kernel) c583tlll_closed c583tllr_closed
theorem c583tlrll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlrll.values = true := by
  decide +kernel
theorem c583tlrlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlrlr.values = true := by
  decide +kernel
theorem c583tlrl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c583tlrll c583tlrlr (by decide +kernel) c583tlrll_closed c583tlrlr_closed
theorem c583tlrrl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlrrl.values = true := by
  decide +kernel
theorem c583tlrrr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlrrr.values = true := by
  decide +kernel
theorem c583tlrr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c583tlrrl c583tlrrr (by decide +kernel) c583tlrrl_closed c583tlrrr_closed
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c583tlrl c583tlrr (by decide +kernel) c583tlrl_closed c583tlrr_closed
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trlll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trlll.values = true := by
  decide +kernel
theorem c583trllr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trllr.values = true := by
  decide +kernel
theorem c583trll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c583trlll c583trllr (by decide +kernel) c583trlll_closed c583trllr_closed
theorem c583trlrl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trlrl.values = true := by
  decide +kernel
theorem c583trlrr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trlrr.values = true := by
  decide +kernel
theorem c583trlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c583trlrl c583trlrr (by decide +kernel) c583trlrl_closed c583trlrr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c583trll c583trlr (by decide +kernel) c583trll_closed c583trlr_closed
theorem c583trrll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trrll.values = true := by
  decide +kernel
theorem c583trrlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trrlr.values = true := by
  decide +kernel
theorem c583trrl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c583trrll c583trrlr (by decide +kernel) c583trrll_closed c583trrlr_closed
theorem c583trrrl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trrrl.values = true := by
  decide +kernel
theorem c583trrrr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trrrr.values = true := by
  decide +kernel
theorem c583trrr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50175) c583trrrl c583trrrr (by decide +kernel) c583trrrl_closed c583trrrr_closed
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c583trrl c583trrr (by decide +kernel) c583trrl_closed c583trrr_closed
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 25166715207
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00f703d30f40010000c00f003001
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f38ccef338c0ec0c8c32f0cbc0e
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3c0cc0f3c3cfcf3
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 8549115207
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e03cc03230f4f3d30f8001fc03cc00c000003003c003c0003d
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 9829115207
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e03cc03230f4f3d30f8301f3000013c000003003c00fc0003d
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 11109115207
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3303cc00004f000000c00f003f00
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03cc3320cf4f3d00c8c3e
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 21349115207
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1f3003c0ff00f000000c00f003f00
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e03cc03200f4c3d3cf4c3e
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 22629115207
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7cc03f03fc03c03f000000c00f000cc0
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e3cf80f33cf403200f4c3d0cf4332
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 22635515207
noncomputable def c590tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23b88a77aed02637adebb4098800a9b500017adf2963b880029b5026229debb400000022010000013a6753168000508000000004037168000100000e0009c400002a77ca5
noncomputable def c590tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdc7629de35931daa778d6dc76002a338004804e8ce4c7629de35931d80028cedc76000a33a3b880006aa00000110e0a3b8800068a02620009ae931d800a8ce
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454807345901) c590tll c590tlr
noncomputable def c590trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1229de398004aa778e68ee33bd7778098d6f5dde8ee35bd77780988153dde8ee2054f7780988053dde4c777ade35b71ddeb78d68ee2014f778098cef5dde
noncomputable def c590trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c775bd6f1f71dd6f5bc74c773bd6f1f71dcef5bc700135bd6f1f71d8053bc70012054ef1c00056f94830000274d20c0004ef94834c76014ef1c004cef5bc7
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1307277542) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3787534596310) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17add53b8a77adeb3bd40a98053009c00280010000), (unpackWindows 6 3 5 0x371da63b8ee204c40048000), c590t⟩
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tll.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlr.values = true := by
  decide +kernel
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454807345901) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trl.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trr.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1307277542) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3787534596310) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 23915515207
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f8f03e000c8f032fc0c8003d3c0f7f00000000300000007f03d
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fff3fe003cc30ff00ff833fe0c3f8f0fefc3f8f3fe
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 2) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 25195515207
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbc3d00cbc32000403d0000c00f000c3d
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff03cc3f3f3f8ffefff80ff
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 11118715207
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fbf03e000cbf0320c0f8003d3c0f7f00000000300000007f03d
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf3c3cff0f30c33ff033003cff33e0ccf8f33e3c0cc30f3
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 22638715207
noncomputable def c594tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf4f0fd000f4f03dfc0f43fc000007f0000000030000cf000fc1
noncomputable def c594tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03203cc8fffdffff40032fcff40ffd00ff433fd3cff43ffd
noncomputable def c594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c594tll c594tlr
noncomputable def c594trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f303fccf033003cc0cf3fcff83ffe0fcfbf0fe0cffbfffe
noncomputable def c594trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3ffffc3fc33fffc0fc30ff3c3fcf3ff
noncomputable def c594tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65523) c594trl c594trr
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c594t⟩
theorem c594tll_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tll.values = true := by
  decide +kernel
theorem c594tlr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tlr.values = true := by
  decide +kernel
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c594tll c594tlr (by decide +kernel) c594tll_closed c594tlr_closed
theorem c594trl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trl.values = true := by
  decide +kernel
theorem c594trr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594trr.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65523) c594trl c594trr (by decide +kernel) c594trl_closed c594trr_closed
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 23918715207
noncomputable def c595tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0323c0f7f03d000c80001000003000fc000003d
noncomputable def c595tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff003cc30ff3c3fff3fe00ff833fe3cff8f033
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c595t⟩
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tl.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tr.values = true := by
  decide +kernel
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 2) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part029

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part029
noncomputable def c596M : Machine 4 := unpackMachine4 25198715207
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e33fbc3d00cbc32000403d0000c00f000c3d
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc0f30fcccff
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 891515247
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x320fcb03dc3f73fd3f300010000c00333003d
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcfffe03cccf3f3f83fef0f80fe33f8ffe
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 891515267
noncomputable def c598tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcc3ff30f3ccfc33033ccfcf33f00c0c33330000000030003c030f0cc
noncomputable def c598tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcbf3f2fc3c803f20cfcbc0320c3cbc03d00004003d000c8f0f2
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c598tll c598tlr
noncomputable def c598trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fe30ffbc0fe003f8c0fe3c3fbc03e0c0fbfff20ffc8fff2300fbf03e
noncomputable def c598trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cff0f33fffbfffe003cccffef3ffbf3fe0cff8f3fe03ff83ffe
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c598t⟩
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tll.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlr.values = true := by
  decide +kernel
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trl.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trr.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 891515467
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc803d00c8ffc0000c0033f0001
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccffefffbcfef0f80fe33f83fe
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 2181115207
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200380f30004c010003000300003d
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 2184315207
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200380f30004c010003000300003d
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 2187515207
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200380f30004c010003000300003d
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 2190715207
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc300f3c0cc00330c0cff033000c83001000f4300000000c00000004000e
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 2197115207
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200380f30004c010003000300003d
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 2200315207
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200380f30004c010003000300003d
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 2203515207
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200380f30004c010003000300003d
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 2206715207
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xef00403d00c800100030003000c01
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc33f03803330cc0f3
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 2213115207
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200f80f30004c010003000300003d
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 2216315207
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200f80f30004c010003000300003d
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 2222715207
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0ff0cc0f3f0f803e30f8c3300f4c01f004c0000030000004032
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 2229115207
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x40c0c30330000030003000f00
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c0f3303c0320c04f0100f403e
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 2232315207
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01c300cc0000730000030003000f00
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f00f80f3303c032030403d0cf4332
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 2238715207
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03200f80f30004c010003000300003d
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 4737915207
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8c03df00f40001000003000cc000003d
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c300f3c03cf0f3f00c800f30c3cff0f3
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcf0fc300), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 8577915467
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1fc03cc000f03000000c00f000f00
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03ccc0f3c3cc3230f4f3d00c8f32
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 11179515207
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7cc0000403d3c03f000000c00f000cc0
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f3303cf0f0cc8f323cf403230c803e
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 14977915327
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff30f403203ccc0c0007c000000c00003003d
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 14977915527
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf03c0ff00c3c3c03f000000c00f003cc0
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f330fcf3f30f4f3d000430100f4032
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 17592315207
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32fff40320ff4cfdf3f4ffdf0f403d30f7c000000c0000040fd
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff0fcfffe03cfcfef0f8cfe3ff8c3f
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 21377915387
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d33300010c040c00000c003c000cc
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f0ccc0f333cfc3f
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 21377915427
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf03c0ff00c3c3c03f000000c00f003cc0
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc0f330fcf3f30f4f3d000430100f4032
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 23979515207
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03efc0fbf032000c8f0320c0f8003d3c0f7f00000000300000007f03d
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff003cc303f0c3fc33fe3cffbf0fe0c3f8f0fe00ffbf3fe
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 2433915227
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c03f2003cc0032000f4303d0c0c800013003030cc3c0000000c0000300000030c001
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 3713915227
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf00fc800f3000c8003d0c0f4303200004c00c0c33030000000300003c000c001
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 8833915227
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00c33030fc0000c0303003c0030c000000300000c0003c00
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30033c00320c0c803f233004003d00004c00103004303d
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 10113915227
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3303030ccc0c003300300330c000f00030000000300003c000fc00
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00cf0c0c80c3200fc8303d030f4030130004cc01000f40032
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 11393915227
noncomputable def c627tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c003c003f000f0000000300000c0030c00
noncomputable def c627tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330cc0c30c303cc0c030030c0c3300c00c
noncomputable def c627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62208) c627tll c627tlr
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c00f3033cc03320c0c83c3200fc8033d0c0f43c3d30c04000130004cc01000f40032
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c627t⟩
theorem c627tll_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tll.values = true := by
  decide +kernel
theorem c627tlr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tlr.values = true := by
  decide +kernel
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62208) c627tll c627tlr (by decide +kernel) c627tll_closed c627tlr_closed
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 16513915227
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff00fc800f3000c8003d0c0f4303200004c00c0c33030000000300003c000c001
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 21633915227
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0c0c33003c0c3c003f00300330c000f00030000000300003c000fc00
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00ff0c0c80c3200fc8303d030f40f0130004cc01000f40032
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 22913915227
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf330cf0c0c330c00cc0f0033c0330330f000f000fc003c0000000c00003000c3000ff00
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc00f3033cc0f320c0c83c3200fc80f3d0c0f43c3d00f04c00133004cf01000f40032
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 24193915227
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff00fc800f3000c8003d0c0f4303200004c00c0c33030000000300003c000c001
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1157115247
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf300c83f20f3800100f40cc0000c00333303d
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1160315247
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f4fcc0000c003330001
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3cecff40320fc80f3
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1163515247
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333cc0ce0fc800e0f3803dc0f4ccc0000c000004032
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 1173115247
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f3000100f4f000000c000c00ccc
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0f333cc3f2c3f73fd00c83ce
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 1176315247
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d000430100f4ccc0000c003c00fcc
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0f333cc3f2c3f73fd00c83ce
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 1179515247
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4fcc000403d3300fc00000c003c00ccc
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ce03cccf300c8332ccf70fdcff43f2
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 1189115247
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf333cc0320fc83fe000403d0000c00333303d
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 1205115247
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3f300010c043c00000c003c00ccc
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30ff80f333cc032ccf70fdcff43f2
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 1208315247
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f4fcc00043c13300fc00000c003c00ccc
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3fe03cccf300c8332ccf70fdcff43f2
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 1211515247
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff303cccf30fcb3fd00c83fec0f400100f4ccc0000c003f330fd
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 1214715247
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fe00c83f203cf0fd00f703d3f300003000ccc00073fd
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 1160315267
noncomputable def c643tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ccfc33033cc3cf3030cc000003000cc000f0cc
noncomputable def c643tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00f7003d300f700013ff33ffcc00004003d
noncomputable def c643tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c643tlll c643tllr
noncomputable def c643tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ffd30ff7c3fd03ff403fdc03f4c0fdf03f703fd
noncomputable def c643tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc833f23cfcbc032f3ff40032300c803f2
noncomputable def c643tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c643tlrl c643tlrr
noncomputable def c643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c643tll c643tlr
noncomputable def c643trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3ce3033bc0ce00f38c00e0ffc8fff2fffcbc00e
noncomputable def c643trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3bcfce0ff380fce0cf38f3cefcf38cfce
noncomputable def c643trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c643trll c643trlr
noncomputable def c643trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f3fc3cc03f330fcc30f3003ccc0f3f03ccf0f3
noncomputable def c643trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcc3ff33ffcccff33cfcff3f303fcfcff3
noncomputable def c643trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c643trrl c643trrr
noncomputable def c643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c643trl c643trr
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c643t⟩
theorem c643tlll_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tlll.values = true := by
  decide +kernel
theorem c643tllr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tllr.values = true := by
  decide +kernel
theorem c643tll_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c643tlll c643tllr (by decide +kernel) c643tlll_closed c643tllr_closed
theorem c643tlrl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tlrl.values = true := by
  decide +kernel
theorem c643tlrr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tlrr.values = true := by
  decide +kernel
theorem c643tlr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c643tlrl c643tlrr (by decide +kernel) c643tlrl_closed c643tlrr_closed
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c643tll c643tlr (by decide +kernel) c643tll_closed c643tlr_closed
theorem c643trll_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trll.values = true := by
  decide +kernel
theorem c643trlr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trlr.values = true := by
  decide +kernel
theorem c643trl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c643trll c643trlr (by decide +kernel) c643trll_closed c643trlr_closed
theorem c643trrl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trrl.values = true := by
  decide +kernel
theorem c643trrr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trrr.values = true := by
  decide +kernel
theorem c643trr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c643trrl c643trrr (by decide +kernel) c643trrl_closed c643trrr_closed
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c643trl c643trr (by decide +kernel) c643trl_closed c643trr_closed
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 1163515267
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f4c03d000070001000f730cc3c33330000000030000c333f0cc
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f23cfc8c3f2f0fc833f2f00c803f2000cb0032300cb03f2
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c644tll c644tlr
noncomputable def c644trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3bc3cef033803cec0f3800cec0338c00e0003b000ef0038c0ce
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3cfc0f30c3cf30f3003cf00f3ccf38f3cefcf38c0f3
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trl.values = true := by
  decide +kernel
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 1173115267
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c83f2c0380010000c00333003d
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 1176315267
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e03cc0320fc800e0004c010000c00333003d
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 1182715267
noncomputable def c647tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0c0cc33330ccc0333cc0ccf033c0ccfc033c00ccc0330000000030000f00330c0
noncomputable def c647tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c8c332000c8c33d33cf4c032300f40001000f43ccc0c33330cccf330cc3d
noncomputable def c647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c647tll c647tlr
noncomputable def c647trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3ce3333803ce30338cf0e003380cce33038c3f230038ccf2303c80cf200fc8c30e
noncomputable def c647trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cf3cf30c3cf3f33003cf30f303ccc3333ccccf3c33cc0cc3c3300ccc3f33
noncomputable def c647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c647trl c647trr
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c647t⟩
theorem c647tll_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tll.values = true := by
  decide +kernel
theorem c647tlr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tlr.values = true := by
  decide +kernel
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c647tll c647tlr (by decide +kernel) c647tll_closed c647tlr_closed
theorem c647trl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647trl.values = true := by
  decide +kernel
theorem c647trr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647trr.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c647trl c647trr (by decide +kernel) c647trl_closed c647trr_closed
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 1189115267
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30c3ccc03e000c803f200ff80001000f730000000030000c330c03d
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 1192315267
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc003200fc8c03e0000730010000030000c330003d
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 1205115267
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333e03cc3f20cf4032c0f8ccc0004f000000c00330003d
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 1208315267
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040010304cc00000c003c00ccc
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33eccf83f20cf40320ccb03e
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 1211515267
noncomputable def c652tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf303fccfc33033cc3cf33f00c0c33330000000030003c030f0cc
noncomputable def c652tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20cfc830f23c3cbf0f2f00f40032fff300001000f7c032
noncomputable def c652tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c652tll c652tlr
noncomputable def c652trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fef0ffbc03e303fbc0fe3ffcbfff2fcfc80ff20ffc8c03e
noncomputable def c652trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3ccfffeffff800f333ffbcffe3cffbf3fe03ff83ffe
noncomputable def c652tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c652trl c652trr
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c652t⟩
theorem c652tll_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tll.values = true := by
  decide +kernel
theorem c652tlr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tlr.values = true := by
  decide +kernel
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c652tll c652tlr (by decide +kernel) c652tll_closed c652tlr_closed
theorem c652trl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652trl.values = true := by
  decide +kernel
theorem c652trr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652trr.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c652trl c652trr (by decide +kernel) c652trl_closed c652trr_closed
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 1214715267
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcf3fec3f83fe03cc3f200f40323f300003000ccc000703e
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 2433915287
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d0c0f40001fc03030cc30004000c0c03030000000300003c000f00c
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c00cf300cfc033003cff0f200fc830f20c0c800f23c3c80033
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 4993915287
noncomputable def c655tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bde0556d90ef78055b647bde0156d900778155b64000e000a0400038a15b2400000000402d268000100b49a00014200778055b64
noncomputable def c655tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7da40001aa8000004438200010aa4e09f69000068a7da4000aad4f69000aab5000000088040000050a9d3da4000aad5f69000aab5
noncomputable def c655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128023477092) c655tll c655tlr
noncomputable def c655trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ec015732cef7aab97da7bdeaae5f680000a154837bde2ae5f68003aab97da000e2ae5f680778ab97da3bde2ae5f68077aab97da
noncomputable def c655trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b00509577bec000a55cefb000a9577bec002a55defb0155ccb7bec015732c07b0155ccb3bec055732cefb0002957
noncomputable def c655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029450325195) c655trl c655trr
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1058977883842) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x28540aa805500a000280010000), (unpackWindows 10 3 5 0x1efb1df601ecfb48f693def3bde03bc0038000), c655t⟩
theorem c655tll_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tll.values = true := by
  decide +kernel
theorem c655tlr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tlr.values = true := by
  decide +kernel
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128023477092) c655tll c655tlr (by decide +kernel) c655tll_closed c655tlr_closed
theorem c655trl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655trl.values = true := by
  decide +kernel
theorem c655trr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655trr.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029450325195) c655trl c655trr (by decide +kernel) c655trl_closed c655trr_closed
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1058977883842) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 8833915287
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00c83f203cc0010000c00333003d
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 11393915287
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3300ccc0004f000000c00f003f00
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cf00fcc3c3320cf403230c83f2
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 21633915287
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fccfc3f20cf403203ccccc0004f000000c00330003d
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 6273915427
noncomputable def c659tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c3e000bad21af8000eb4d6be0003ad00038002910000000004035fe800010087fa00014200038a59ea4
noncomputable def c659tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x110e0b5af80027f53c3e0029fd407e804a7d501fa014ab9000000022010000014b2761af80027f5
noncomputable def c659tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1089445307720) c659tll c659tlr
noncomputable def c659trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c2c0009aaf5ab000068b86ac0001aac078004dfda3c340037f6a1ad000dfdad6b40037f680000a59483
noncomputable def c659trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e0053f5fe1ad004fd7fd6b4013f5fc003894f877d6b4000acfcf0d000ab3f01e0012acfcf0d004fd7f
noncomputable def c659tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2314182077247) c659trl c659trr
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78812034) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x52c8052009400280010000), (unpackWindows 10 3 5 0x35afc35f3c3e03f75ad435a3c3403c00038000), c659t⟩
theorem c659tll_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tll.values = true := by
  decide +kernel
theorem c659tlr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tlr.values = true := by
  decide +kernel
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1089445307720) c659tll c659tlr (by decide +kernel) c659tll_closed c659tlr_closed
theorem c659trl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659trl.values = true := by
  decide +kernel
theorem c659trr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659trr.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2314182077247) c659trl c659trr (by decide +kernel) c659trl_closed c659trr_closed
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 2) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78812034) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 8833915427
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cf303c3c3cf0f00fc03c000000c000c00cc0
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf0fc80f3033cf3dfcf7c3d00f4c3d0cf4032
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 10113915427
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c07c3cfcf0cfc3c03f000000c00f003cc0
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c3f203cc0cf3cf7f3d30f7c3d0cf4032
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 12673915427
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf4c3df0f4001fcf0cfc00f7c3cf300c3c3c000003003c00fc00f3c
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3fc0f0c3ff0f003c33303cc3f200c80f200ccc0f
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 15233915427
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fc3f2f0f403203cc03d33f000130f00003003c00f0f0c3d
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 16513915427
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff0fcbc3d00c80f300f4cfc0007c000000c00f0f0c3d
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 21633915427
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0ffc33f3c3cfcf3cfc0f03f00f303c000000c003c03fc0
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0f300c83f203ffc3d3cf403d000430130f7f3d
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 22913915427
noncomputable def c666tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03303cc03f00f000000c00f003f00
noncomputable def c666tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40010f04ffcfcf0cfcf3f3ffc
noncomputable def c666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c666tll c666tlr
noncomputable def c666trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323ff7ffd00cbf3df0f433d3cf43fd
noncomputable def c666trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff03cc3f303ffcff
noncomputable def c666tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c666trl c666trr
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c666t⟩
theorem c666tll_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tll.values = true := by
  decide +kernel
theorem c666tlr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tlr.values = true := by
  decide +kernel
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c666tll c666tlr (by decide +kernel) c666tll_closed c666tlr_closed
theorem c666trl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666trl.values = true := by
  decide +kernel
theorem c666trr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666trr.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c666trl c666trr (by decide +kernel) c666trl_closed c666trr_closed
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 25473915427
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f4ffcfff0001f0f0cfc0000c00f003cfc
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0ff00c83f203cccff
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 10113915447
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3333c0320cf7f3d0fc800100f4f000000c0033f3c3d
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 16513915447
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0320fc80f3000403d0000c0033f3c3d
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 21633915447
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3df0f4ffc00043010f00cfc0000c003c003fc
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0f333fc3fffff403233f7cfd3ff43f2
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 22913915447
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333fc3f2fff403203cfcfd00f7c3d3ff00003000cfc00043fd
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 25473915447
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc0f300c83f20fcfcfd00f7c3d3ff00003000cfc0007ffd
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 1157115467
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0380f300380320fc8c0ef0040013004c00000300033f003d
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 1163515467
noncomputable def c674tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f4c03d000070001000f730fc3c3f330000000030000c3f3f0fc
noncomputable def c674tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f23cfc8c3f2f0fc833f2f00c803f2000cb0032300cb03f2
noncomputable def c674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c674tll c674tlr
noncomputable def c674trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3bc3cef033803cec0f3800cec0338f00e0003b000efc038c0ce
noncomputable def c674trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f3fc3cfc0f30c3cf30f3003cf00f3ccf38f3cefcf38c0f3
noncomputable def c674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c674trl c674trr
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c674t⟩
theorem c674tll_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tll.values = true := by
  decide +kernel
theorem c674tlr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tlr.values = true := by
  decide +kernel
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c674tll c674tlr (by decide +kernel) c674tll_closed c674tlr_closed
theorem c674trl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trl.values = true := by
  decide +kernel
theorem c674trr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674trr.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c674trl c674trr (by decide +kernel) c674trl_closed c674trr_closed
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 1179515467
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e03cc3f20038c0e000403d0000c0033f0032
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 1192315467
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03cc0320fc8c3e0007c010000c0033f003d
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 1205115467
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c83f2f0f80010000c0033f003d
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 1211515467
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33ffbffef3fbc3e33f83fe00c800100f4cfc0000c003ff03f2
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 10113915487
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3c0cf03cc0320fcbc0f00f40010c04f000000c0033f0c3d
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 21633915487
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00c83f203cc0010000c0033f003d
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 22913915487
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d0cf4ffc00043c13300fc00000c003c00cfc
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3ff3fc3ff0fc80f33ff40320ccbc3f
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 25473915487
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc3f200f40323ff00003000cfc00040f3
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part029
