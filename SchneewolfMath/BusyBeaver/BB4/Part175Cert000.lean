import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c0M : Machine 4 := unpackMachine4 1059853257
noncomputable def c0t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333008c3e0f3400d33373cd03c40cc00c4cf000c3c30c0330f1
noncomputable def c0S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c0t⟩
theorem c0t_closed : every (GhostNGram.checkLocal c0M c0S 1) c0t.values = true := by
  decide +kernel
noncomputable def c0 : VerifiedNonhalting4 := ⟨c0M,
  GhostNGram.check_neverHalts c0M c0S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c0t_closed)⟩
noncomputable def c1M : Machine 4 := unpackMachine4 1059853277
noncomputable def c1tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f1c3c300c00c3c3003c3c0c
noncomputable def c1tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f8cfef3f8002ffc4ccdf337002
noncomputable def c1t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1tl c1tr
noncomputable def c1S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1t⟩
theorem c1tl_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tl.values = true := by
  decide +kernel
theorem c1tr_closed : every (GhostNGram.checkLocal c1M c1S 1) c1tr.values = true := by
  decide +kernel
theorem c1t_closed : every (GhostNGram.checkLocal c1M c1S 1) c1t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1tl c1tr (by decide +kernel) c1tl_closed c1tr_closed
noncomputable def c1 : VerifiedNonhalting4 := ⟨c1M,
  GhostNGram.check_neverHalts c1M c1S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1t_closed)⟩
noncomputable def c2M : Machine 4 := unpackMachine4 229773297
noncomputable def c2tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f1c3c300c00c3c3003c3c0c
noncomputable def c2tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333fbcfe000c032ffc4ccdf334c3e
noncomputable def c2t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2tl c2tr
noncomputable def c2S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2t⟩
theorem c2tl_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tl.values = true := by
  decide +kernel
theorem c2tr_closed : every (GhostNGram.checkLocal c2M c2S 1) c2tr.values = true := by
  decide +kernel
theorem c2t_closed : every (GhostNGram.checkLocal c2M c2S 1) c2t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2tl c2tr (by decide +kernel) c2tl_closed c2tr_closed
noncomputable def c2 : VerifiedNonhalting4 := ⟨c2M,
  GhostNGram.check_neverHalts c2M c2S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2t_closed)⟩
noncomputable def c3M : Machine 4 := unpackMachine4 548653297
noncomputable def c3t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30030000f0003000f8000230008303e00334c00c003c4f030000c030300003030cd
noncomputable def c3S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c3t⟩
theorem c3t_closed : every (GhostNGram.checkLocal c3M c3S 2) c3t.values = true := by
  decide +kernel
noncomputable def c3 : VerifiedNonhalting4 := ⟨c3M,
  GhostNGram.check_neverHalts c3M c3S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3t_closed)⟩
noncomputable def c4M : Machine 4 := unpackMachine4 1188333297
noncomputable def c4tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c4f31fcc70f10cc700cf0300f000c3c30c3c3331
noncomputable def c4tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3f803330f8cc2f308cfe0308ccdf334f0d0c3730dfc370c2
noncomputable def c4t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c4tl c4tr
noncomputable def c4S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4t⟩
theorem c4tl_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tl.values = true := by
  decide +kernel
theorem c4tr_closed : every (GhostNGram.checkLocal c4M c4S 1) c4tr.values = true := by
  decide +kernel
theorem c4t_closed : every (GhostNGram.checkLocal c4M c4S 1) c4t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c4tl c4tr (by decide +kernel) c4tl_closed c4tr_closed
noncomputable def c4 : VerifiedNonhalting4 := ⟨c4M,
  GhostNGram.check_neverHalts c4M c4S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4t_closed)⟩
noncomputable def c5M : Machine 4 := unpackMachine4 1188493297
noncomputable def c5tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30ff3030030cc0c0ccc0f330000c0f0303f0c03f30
noncomputable def c5tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0800020300833020c3340ccd03c30cf0c003c43ccd
noncomputable def c5tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c5tll c5tlr
noncomputable def c5trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cc303e030f83c3e30f080fc230308ccc200f08cfc2
noncomputable def c5trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fcc03f3c0fcc0ff3c03cc0cf3c0ccf0f33003cf0cf3
noncomputable def c5tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199731) c5trl c5trr
noncomputable def c5t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c5tl c5tr
noncomputable def c5S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c5t⟩
theorem c5tll_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tll.values = true := by
  decide +kernel
theorem c5tlr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tlr.values = true := by
  decide +kernel
theorem c5tl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c5tll c5tlr (by decide +kernel) c5tll_closed c5tlr_closed
theorem c5trl_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trl.values = true := by
  decide +kernel
theorem c5trr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5trr.values = true := by
  decide +kernel
theorem c5tr_closed : every (GhostNGram.checkLocal c5M c5S 2) c5tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199731) c5trl c5trr (by decide +kernel) c5trl_closed c5trr_closed
theorem c5t_closed : every (GhostNGram.checkLocal c5M c5S 2) c5t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c5tl c5tr (by decide +kernel) c5tl_closed c5tr_closed
noncomputable def c5 : VerifiedNonhalting4 := ⟨c5M,
  GhostNGram.check_neverHalts c5M c5S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c5t_closed)⟩
noncomputable def c6M : Machine 4 := unpackMachine4 23076653357
noncomputable def c6t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8c3f3337c0230f8c3103c700c00c3c30303000d
noncomputable def c6S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c6t⟩
theorem c6t_closed : every (GhostNGram.checkLocal c6M c6S 1) c6t.values = true := by
  decide +kernel
noncomputable def c6 : VerifiedNonhalting4 := ⟨c6M,
  GhostNGram.check_neverHalts c6M c6S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c6t_closed)⟩
noncomputable def c7M : Machine 4 := unpackMachine4 1061453357
noncomputable def c7tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f133c7cf1f0c7ccc30c40f1f0330f0c033c3000c303003c0ccc
noncomputable def c7tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc33f0fbc3230f8cfe3334f0dfc37c0dffc4c0d0c37ccd
noncomputable def c7t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c7tl c7tr
noncomputable def c7S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c7t⟩
theorem c7tl_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tl.values = true := by
  decide +kernel
theorem c7tr_closed : every (GhostNGram.checkLocal c7M c7S 1) c7tr.values = true := by
  decide +kernel
theorem c7t_closed : every (GhostNGram.checkLocal c7M c7S 1) c7t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c7tl c7tr (by decide +kernel) c7tl_closed c7tr_closed
noncomputable def c7 : VerifiedNonhalting4 := ⟨c7M,
  GhostNGram.check_neverHalts c7M c7S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c7t_closed)⟩
noncomputable def c8M : Machine 4 := unpackMachine4 23078253357
noncomputable def c8tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333300cf0300f000c3030f0c30f0
noncomputable def c8tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc43f13fc4cf130c7c3103c7cf1
noncomputable def c8tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c8tll c8tlr
noncomputable def c8tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fe33fbcfe3ff8c3ef337c32fc37c0d0c34f0d3337c3e
noncomputable def c8t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c8tl c8tr
noncomputable def c8S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c8t⟩
theorem c8tll_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tll.values = true := by
  decide +kernel
theorem c8tlr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tlr.values = true := by
  decide +kernel
theorem c8tl_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c8tll c8tlr (by decide +kernel) c8tll_closed c8tlr_closed
theorem c8tr_closed : every (GhostNGram.checkLocal c8M c8S 1) c8tr.values = true := by
  decide +kernel
theorem c8t_closed : every (GhostNGram.checkLocal c8M c8S 1) c8t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c8tl c8tr (by decide +kernel) c8tl_closed c8tr_closed
noncomputable def c8 : VerifiedNonhalting4 := ⟨c8M,
  GhostNGram.check_neverHalts c8M c8S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c8t_closed)⟩
noncomputable def c9M : Machine 4 := unpackMachine4 1316653377
noncomputable def c9t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0230f80f100c3c30c030ccd
noncomputable def c9S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c9t⟩
theorem c9t_closed : every (GhostNGram.checkLocal c9M c9S 1) c9t.values = true := by
  decide +kernel
noncomputable def c9 : VerifiedNonhalting4 := ⟨c9M,
  GhostNGram.check_neverHalts c9M c9S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c9t_closed)⟩
noncomputable def c10M : Machine 4 := unpackMachine4 2596653377
noncomputable def c10t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3334c0230f803100c3c30c0300f1
noncomputable def c10S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c10t⟩
theorem c10t_closed : every (GhostNGram.checkLocal c10M c10S 1) c10t.values = true := by
  decide +kernel
noncomputable def c10 : VerifiedNonhalting4 := ⟨c10M,
  GhostNGram.check_neverHalts c10M c10S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c10t_closed)⟩
noncomputable def c11M : Machine 4 := unpackMachine4 7716653377
noncomputable def c11t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0230f80f100c3c30c030ccd
noncomputable def c11S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c11t⟩
theorem c11t_closed : every (GhostNGram.checkLocal c11M c11S 1) c11t.values = true := by
  decide +kernel
noncomputable def c11 : VerifiedNonhalting4 := ⟨c11M,
  GhostNGram.check_neverHalts c11M c11S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c11t_closed)⟩
noncomputable def c12M : Machine 4 := unpackMachine4 8996653377
noncomputable def c12t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3334c0230f803100c3c30c0300f1
noncomputable def c12S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c12t⟩
theorem c12t_closed : every (GhostNGram.checkLocal c12M c12S 1) c12t.values = true := by
  decide +kernel
noncomputable def c12 : VerifiedNonhalting4 := ⟨c12M,
  GhostNGram.check_neverHalts c12M c12S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c12t_closed)⟩
noncomputable def c13M : Machine 4 := unpackMachine4 15396653377
noncomputable def c13t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30f8c02f00803f3337c3103c700c00c3c3030c7ccd
noncomputable def c13S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c13t⟩
theorem c13t_closed : every (GhostNGram.checkLocal c13M c13S 1) c13t.values = true := by
  decide +kernel
noncomputable def c13 : VerifiedNonhalting4 := ⟨c13M,
  GhostNGram.check_neverHalts c13M c13S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c13t_closed)⟩
noncomputable def c14M : Machine 4 := unpackMachine4 16676653377
noncomputable def c14t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0230f80f100c3c30c030ccd
noncomputable def c14S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c14t⟩
theorem c14t_closed : every (GhostNGram.checkLocal c14M c14S 1) c14t.values = true := by
  decide +kernel
noncomputable def c14 : VerifiedNonhalting4 := ⟨c14M,
  GhostNGram.check_neverHalts c14M c14S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c14t_closed)⟩
noncomputable def c15M : Machine 4 := unpackMachine4 20516653377
noncomputable def c15t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f803f3334c0230fbc0c03c40f000c3c30c0303f1
noncomputable def c15S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c15t⟩
theorem c15t_closed : every (GhostNGram.checkLocal c15M c15S 1) c15t.values = true := by
  decide +kernel
noncomputable def c15 : VerifiedNonhalting4 := ⟨c15M,
  GhostNGram.check_neverHalts c15M c15S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c15t_closed)⟩
noncomputable def c16M : Machine 4 := unpackMachine4 21796653377
noncomputable def c16t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0230f80f100c3c30c030ccd
noncomputable def c16S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c16t⟩
theorem c16t_closed : every (GhostNGram.checkLocal c16M c16S 1) c16t.values = true := by
  decide +kernel
noncomputable def c16 : VerifiedNonhalting4 := ⟨c16M,
  GhostNGram.check_neverHalts c16M c16S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c16t_closed)⟩
noncomputable def c17M : Machine 4 := unpackMachine4 2598253377
noncomputable def c17t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3334c3230f80f100c3c30c03000d
noncomputable def c17S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c17t⟩
theorem c17t_closed : every (GhostNGram.checkLocal c17M c17S 1) c17t.values = true := by
  decide +kernel
noncomputable def c17 : VerifiedNonhalting4 := ⟨c17M,
  GhostNGram.check_neverHalts c17M c17S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c17t_closed)⟩
noncomputable def c18M : Machine 4 := unpackMachine4 7718253377
noncomputable def c18t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc3e3cf8c323334fcd3ccb0ccc03330cfcc0030f0c0330f3c00f1
noncomputable def c18S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c18t⟩
theorem c18t_closed : every (GhostNGram.checkLocal c18M c18S 1) c18t.values = true := by
  decide +kernel
noncomputable def c18 : VerifiedNonhalting4 := ⟨c18M,
  GhostNGram.check_neverHalts c18M c18S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c18t_closed)⟩
noncomputable def c19M : Machine 4 := unpackMachine4 8998253377
noncomputable def c19t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c8ff230f80f1333700c00c3c300cc4c32
noncomputable def c19S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c19t⟩
theorem c19t_closed : every (GhostNGram.checkLocal c19M c19S 1) c19t.values = true := by
  decide +kernel
noncomputable def c19 : VerifiedNonhalting4 := ⟨c19M,
  GhostNGram.check_neverHalts c19M c19S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c19t_closed)⟩
noncomputable def c20M : Machine 4 := unpackMachine4 15398253377
noncomputable def c20tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d33c7cf1303700c00c3030f0c00f1
noncomputable def c20tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ef334c32f0cbc3e
noncomputable def c20t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c20tl c20tr
noncomputable def c20S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c20t⟩
theorem c20tl_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tl.values = true := by
  decide +kernel
theorem c20tr_closed : every (GhostNGram.checkLocal c20M c20S 1) c20tr.values = true := by
  decide +kernel
theorem c20t_closed : every (GhostNGram.checkLocal c20M c20S 1) c20t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c20tl c20tr (by decide +kernel) c20tl_closed c20tr_closed
noncomputable def c20 : VerifiedNonhalting4 := ⟨c20M,
  GhostNGram.check_neverHalts c20M c20S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c20t_closed)⟩
noncomputable def c21M : Machine 4 := unpackMachine4 16678253377
noncomputable def c21t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230f80f100c3c30c030ccd
noncomputable def c21S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c21t⟩
theorem c21t_closed : every (GhostNGram.checkLocal c21M c21S 1) c21t.values = true := by
  decide +kernel
noncomputable def c21 : VerifiedNonhalting4 := ⟨c21M,
  GhostNGram.check_neverHalts c21M c21S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c21t_closed)⟩
noncomputable def c22M : Machine 4 := unpackMachine4 20518253377
noncomputable def c22tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc333cccf03330cfc303f0ffc3f3000c3c30f3c300c
noncomputable def c22tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff80ff30f8f3e33f8fcd30c83f1ff300f13334f32
noncomputable def c22t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c22tl c22tr
noncomputable def c22S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c22t⟩
theorem c22tl_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tl.values = true := by
  decide +kernel
theorem c22tr_closed : every (GhostNGram.checkLocal c22M c22S 1) c22tr.values = true := by
  decide +kernel
theorem c22t_closed : every (GhostNGram.checkLocal c22M c22S 1) c22t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c22tl c22tr (by decide +kernel) c22tl_closed c22tr_closed
noncomputable def c22 : VerifiedNonhalting4 := ⟨c22M,
  GhostNGram.check_neverHalts c22M c22S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c22t_closed)⟩
noncomputable def c23M : Machine 4 := unpackMachine4 21798253377
noncomputable def c23t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe03fcccd30c8c3ef0300f100c3c30c0303f1
noncomputable def c23S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c23t⟩
theorem c23t_closed : every (GhostNGram.checkLocal c23M c23S 1) c23t.values = true := by
  decide +kernel
noncomputable def c23 : VerifiedNonhalting4 := ⟨c23M,
  GhostNGram.check_neverHalts c23M c23S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c23t_closed)⟩
noncomputable def c24M : Machine 4 := unpackMachine4 164173397
noncomputable def c24t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc0330f8ccd300800303c4031c0c400c00c3c30c0330f1
noncomputable def c24S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c24t⟩
theorem c24t_closed : every (GhostNGram.checkLocal c24M c24S 1) c24t.values = true := by
  decide +kernel
noncomputable def c24 : VerifiedNonhalting4 := ⟨c24M,
  GhostNGram.check_neverHalts c24M c24S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c24t_closed)⟩
noncomputable def c25M : Machine 4 := unpackMachine4 165773397
noncomputable def c25t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f30330f8ccd30c8c0303c70ccc0c700c00c3c3003330f1
noncomputable def c25S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c25t⟩
theorem c25t_closed : every (GhostNGram.checkLocal c25M c25S 1) c25t.values = true := by
  decide +kernel
noncomputable def c25 : VerifiedNonhalting4 := ⟨c25M,
  GhostNGram.check_neverHalts c25M c25S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c25t_closed)⟩
noncomputable def c26M : Machine 4 := unpackMachine4 419213397
noncomputable def c26t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc033334c3e000f00c00c3c3000300f1
noncomputable def c26S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c26t⟩
theorem c26t_closed : every (GhostNGram.checkLocal c26M c26S 1) c26t.values = true := by
  decide +kernel
noncomputable def c26 : VerifiedNonhalting4 := ⟨c26M,
  GhostNGram.check_neverHalts c26M c26S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c26t_closed)⟩
noncomputable def c27M : Machine 4 := unpackMachine4 483213397
noncomputable def c27t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cccd30f80f100c3c30c03000d
noncomputable def c27S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c27t⟩
theorem c27t_closed : every (GhostNGram.checkLocal c27M c27S 1) c27t.values = true := by
  decide +kernel
noncomputable def c27 : VerifiedNonhalting4 := ⟨c27M,
  GhostNGram.check_neverHalts c27M c27S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c27t_closed)⟩
noncomputable def c28M : Machine 4 := unpackMachine4 548173397
noncomputable def c28t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300c03e333400230fb00c03c7c3000c0c3000300cd
noncomputable def c28S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c28t⟩
theorem c28t_closed : every (GhostNGram.checkLocal c28M c28S 1) c28t.values = true := by
  decide +kernel
noncomputable def c28 : VerifiedNonhalting4 := ⟨c28M,
  GhostNGram.check_neverHalts c28M c28S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c28t_closed)⟩
noncomputable def c29M : Machine 4 := unpackMachine4 548653397
noncomputable def c29t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300c03e333400230fb00c03c7c3000c0c3000300cd
noncomputable def c29S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c29t⟩
theorem c29t_closed : every (GhostNGram.checkLocal c29M c29S 1) c29t.values = true := by
  decide +kernel
noncomputable def c29 : VerifiedNonhalting4 := ⟨c29M,
  GhostNGram.check_neverHalts c29M c29S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c29t_closed)⟩
noncomputable def c30M : Machine 4 := unpackMachine4 550093397
noncomputable def c30t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0330f80030fc803203c803e033700c03c7c3000c0c300030ccd
noncomputable def c30S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c30t⟩
theorem c30t_closed : every (GhostNGram.checkLocal c30M c30S 1) c30t.values = true := by
  decide +kernel
noncomputable def c30 : VerifiedNonhalting4 := ⟨c30M,
  GhostNGram.check_neverHalts c30M c30S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c30t_closed)⟩
noncomputable def c31M : Machine 4 := unpackMachine4 550253397
noncomputable def c31tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3300f1c03030ccc33f30f3c3c3000c0c303cc000c
noncomputable def c31tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03030cf3e000cc030cc803e3334fcd00c8c3e
noncomputable def c31t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c31tl c31tr
noncomputable def c31S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c31t⟩
theorem c31tl_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tl.values = true := by
  decide +kernel
theorem c31tr_closed : every (GhostNGram.checkLocal c31M c31S 1) c31tr.values = true := by
  decide +kernel
theorem c31t_closed : every (GhostNGram.checkLocal c31M c31S 1) c31t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c31tl c31tr (by decide +kernel) c31tl_closed c31tr_closed
noncomputable def c31 : VerifiedNonhalting4 := ⟨c31M,
  GhostNGram.check_neverHalts c31M c31S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c31t_closed)⟩
noncomputable def c32M : Machine 4 := unpackMachine4 10019213397
noncomputable def c32tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330ccf03330cfc300f0f3c033000c3c30fcc300c
noncomputable def c32tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33303ccfe30cc3333f34c3e0fc400d3334f3e
noncomputable def c32t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c32tl c32tr
noncomputable def c32S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c32t⟩
theorem c32tl_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tl.values = true := by
  decide +kernel
theorem c32tr_closed : every (GhostNGram.checkLocal c32M c32S 1) c32tr.values = true := by
  decide +kernel
theorem c32t_closed : every (GhostNGram.checkLocal c32M c32S 1) c32t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c32tl c32tr (by decide +kernel) c32tl_closed c32tr_closed
noncomputable def c32 : VerifiedNonhalting4 := ⟨c32M,
  GhostNGram.check_neverHalts c32M c32S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c32t_closed)⟩
noncomputable def c33M : Machine 4 := unpackMachine4 11299213397
noncomputable def c33tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc300cc0c3300cf03330cf3c3f3003c3c3000c0c303cc000c
noncomputable def c33tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cccc0f30cccfe00cc33330f8fcd00f80cd03c43f13334f3e
noncomputable def c33t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c33tl c33tr
noncomputable def c33S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c33t⟩
theorem c33tl_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tl.values = true := by
  decide +kernel
theorem c33tr_closed : every (GhostNGram.checkLocal c33M c33S 1) c33tr.values = true := by
  decide +kernel
theorem c33t_closed : every (GhostNGram.checkLocal c33M c33S 1) c33t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c33tl c33tr (by decide +kernel) c33tl_closed c33tr_closed
noncomputable def c33 : VerifiedNonhalting4 := ⟨c33M,
  GhostNGram.check_neverHalts c33M c33S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c33t_closed)⟩
noncomputable def c34M : Machine 4 := unpackMachine4 2467213397
noncomputable def c34t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3e03f8c3330300f100c3c30c030ccd
noncomputable def c34S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c34t⟩
theorem c34t_closed : every (GhostNGram.checkLocal c34M c34S 1) c34t.values = true := by
  decide +kernel
noncomputable def c34 : VerifiedNonhalting4 := ⟨c34M,
  GhostNGram.check_neverHalts c34M c34S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c34t_closed)⟩
noncomputable def c35M : Machine 4 := unpackMachine4 8867213397
noncomputable def c35t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3e03f8c3330300f100c3c30c030ccd
noncomputable def c35S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c35t⟩
theorem c35t_closed : every (GhostNGram.checkLocal c35M c35S 1) c35t.values = true := by
  decide +kernel
noncomputable def c35 : VerifiedNonhalting4 := ⟨c35M,
  GhostNGram.check_neverHalts c35M c35S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c35t_closed)⟩
noncomputable def c36M : Machine 4 := unpackMachine4 19107213397
noncomputable def c36t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3e03f8c3330300f100c3c30c030ccd
noncomputable def c36S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c36t⟩
theorem c36t_closed : every (GhostNGram.checkLocal c36M c36S 1) c36t.values = true := by
  decide +kernel
noncomputable def c36 : VerifiedNonhalting4 := ⟨c36M,
  GhostNGram.check_neverHalts c36M c36S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c36t_closed)⟩
noncomputable def c37M : Machine 4 := unpackMachine4 22947213397
noncomputable def c37t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3e03f8c3330300f100c3c30c030ccd
noncomputable def c37S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c37t⟩
theorem c37t_closed : every (GhostNGram.checkLocal c37M c37S 1) c37t.values = true := by
  decide +kernel
noncomputable def c37 : VerifiedNonhalting4 := ⟨c37M,
  GhostNGram.check_neverHalts c37M c37S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c37t_closed)⟩
noncomputable def c38M : Machine 4 := unpackMachine4 3811213397
noncomputable def c38t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3334c3e30cc0f100c3c30c03000d
noncomputable def c38S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c38t⟩
theorem c38t_closed : every (GhostNGram.checkLocal c38M c38S 1) c38t.values = true := by
  decide +kernel
noncomputable def c38 : VerifiedNonhalting4 := ⟨c38M,
  GhostNGram.check_neverHalts c38M c38S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c38t_closed)⟩
noncomputable def c39M : Machine 4 := unpackMachine4 5091213397
noncomputable def c39t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03cc3f300cc03e30f8c33033700c03c7c3000c0c300030ccd
noncomputable def c39S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c39t⟩
theorem c39t_closed : every (GhostNGram.checkLocal c39M c39S 1) c39t.values = true := by
  decide +kernel
noncomputable def c39 : VerifiedNonhalting4 := ⟨c39M,
  GhostNGram.check_neverHalts c39M c39S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c39t_closed)⟩
noncomputable def c40M : Machine 4 := unpackMachine4 16611213397
noncomputable def c40tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d33c7cf1303700c00c3030f0c00f1
noncomputable def c40tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc33f334c3ef0fbc33
noncomputable def c40t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c40tl c40tr
noncomputable def c40S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c40t⟩
theorem c40tl_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tl.values = true := by
  decide +kernel
theorem c40tr_closed : every (GhostNGram.checkLocal c40M c40S 1) c40tr.values = true := by
  decide +kernel
theorem c40t_closed : every (GhostNGram.checkLocal c40M c40S 1) c40t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c40tl c40tr (by decide +kernel) c40tl_closed c40tr_closed
noncomputable def c40 : VerifiedNonhalting4 := ⟨c40M,
  GhostNGram.check_neverHalts c40M c40S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c40t_closed)⟩
noncomputable def c41M : Machine 4 := unpackMachine4 17891213397
noncomputable def c41t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e30cc0f100c3c30c030ccd
noncomputable def c41S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c41t⟩
theorem c41t_closed : every (GhostNGram.checkLocal c41M c41S 1) c41t.values = true := by
  decide +kernel
noncomputable def c41 : VerifiedNonhalting4 := ⟨c41M,
  GhostNGram.check_neverHalts c41M c41S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c41t_closed)⟩
noncomputable def c42M : Machine 4 := unpackMachine4 1059853457
noncomputable def c42tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cf1c3f0c3103c7cf0c0f3c3000c303033c00fc
noncomputable def c42tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ec0cffcdf008c3e0f373cd3034ccdf334fcd
noncomputable def c42t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c42tl c42tr
noncomputable def c42S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c42t⟩
theorem c42tl_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tl.values = true := by
  decide +kernel
theorem c42tr_closed : every (GhostNGram.checkLocal c42M c42S 1) c42tr.values = true := by
  decide +kernel
theorem c42t_closed : every (GhostNGram.checkLocal c42M c42S 1) c42t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c42tl c42tr (by decide +kernel) c42tl_closed c42tr_closed
noncomputable def c42 : VerifiedNonhalting4 := ⟨c42M,
  GhostNGram.check_neverHalts c42M c42S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c42t_closed)⟩
noncomputable def c43M : Machine 4 := unpackMachine4 10276653457
noncomputable def c43t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f03e30fbc02c334ccd00fb0f130c40f100f003030c3c30c0f00cd
noncomputable def c43S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c43t⟩
theorem c43t_closed : every (GhostNGram.checkLocal c43M c43S 1) c43t.values = true := by
  decide +kernel
noncomputable def c43 : VerifiedNonhalting4 := ⟨c43M,
  GhostNGram.check_neverHalts c43M c43S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c43t_closed)⟩
noncomputable def c44M : Machine 4 := unpackMachine4 23076653457
noncomputable def c44tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4c3c00c3c30c0f3c3c
noncomputable def c44tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33fbcfe30fc0fef337c0230fb0fe
noncomputable def c44t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c44tl c44tr
noncomputable def c44S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c44t⟩
theorem c44tl_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tl.values = true := by
  decide +kernel
theorem c44tr_closed : every (GhostNGram.checkLocal c44M c44S 1) c44tr.values = true := by
  decide +kernel
theorem c44t_closed : every (GhostNGram.checkLocal c44M c44S 1) c44t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c44tl c44tr (by decide +kernel) c44tl_closed c44tr_closed
noncomputable def c44 : VerifiedNonhalting4 := ⟨c44M,
  GhostNGram.check_neverHalts c44M c44S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c44t_closed)⟩
noncomputable def c45M : Machine 4 := unpackMachine4 10278253457
noncomputable def c45tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c4c0dc3c4c3103c4cf103f3cf0c0f3c3000c303033c30fc
noncomputable def c45tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3cf833eccfbf3e30fbfcdf0cb3cdf3343cd3f37c3e
noncomputable def c45t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c45tl c45tr
noncomputable def c45S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c45t⟩
theorem c45tl_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tl.values = true := by
  decide +kernel
theorem c45tr_closed : every (GhostNGram.checkLocal c45M c45S 1) c45tr.values = true := by
  decide +kernel
theorem c45t_closed : every (GhostNGram.checkLocal c45M c45S 1) c45t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c45tl c45tr (by decide +kernel) c45tl_closed c45tr_closed
noncomputable def c45 : VerifiedNonhalting4 := ⟨c45M,
  GhostNGram.check_neverHalts c45M c45S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c45t_closed)⟩
noncomputable def c46M : Machine 4 := unpackMachine4 23078253457
noncomputable def c46tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4c3103c70f1c0f0cfc00c3030f0c3cfc
noncomputable def c46tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff3fe3ffbffe30fbc3e3337ccdf0c83fe
noncomputable def c46t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c46tl c46tr
noncomputable def c46S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c46t⟩
theorem c46tl_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tl.values = true := by
  decide +kernel
theorem c46tr_closed : every (GhostNGram.checkLocal c46M c46S 1) c46tr.values = true := by
  decide +kernel
theorem c46t_closed : every (GhostNGram.checkLocal c46M c46S 1) c46t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c46tl c46tr (by decide +kernel) c46tl_closed c46tr_closed
noncomputable def c46 : VerifiedNonhalting4 := ⟨c46M,
  GhostNGram.check_neverHalts c46M c46S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c46t_closed)⟩
noncomputable def c47M : Machine 4 := unpackMachine4 1059853477
noncomputable def c47t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ec0cf3cd33343cd30080fc03c4cf000c3c30c0f30f1
noncomputable def c47S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c47t⟩
theorem c47t_closed : every (GhostNGram.checkLocal c47M c47S 1) c47t.values = true := by
  decide +kernel
noncomputable def c47 : VerifiedNonhalting4 := ⟨c47M,
  GhostNGram.check_neverHalts c47M c47S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c47t_closed)⟩
noncomputable def c48M : Machine 4 := unpackMachine4 1316653577
noncomputable def c48t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f830f3334cc230fbc3c03c40f000c3c30c0f03f1
noncomputable def c48S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c48t⟩
theorem c48t_closed : every (GhostNGram.checkLocal c48M c48S 1) c48t.values = true := by
  decide +kernel
noncomputable def c48 : VerifiedNonhalting4 := ⟨c48M,
  GhostNGram.check_neverHalts c48M c48S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c48t_closed)⟩
noncomputable def c49M : Machine 4 := unpackMachine4 2596653577
noncomputable def c49t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccc230f80f100c3c30c0f0ccd
noncomputable def c49S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c49t⟩
theorem c49t_closed : every (GhostNGram.checkLocal c49M c49S 1) c49t.values = true := by
  decide +kernel
noncomputable def c49 : VerifiedNonhalting4 := ⟨c49M,
  GhostNGram.check_neverHalts c49M c49S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c49t_closed)⟩
noncomputable def c50M : Machine 4 := unpackMachine4 7716653577
noncomputable def c50tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f303cccf3cf000c3c30fcc3ff0
noncomputable def c50tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e3cf8cc203c4ccd3f34fc2
noncomputable def c50t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c50tl c50tr
noncomputable def c50S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c50t⟩
theorem c50tl_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tl.values = true := by
  decide +kernel
theorem c50tr_closed : every (GhostNGram.checkLocal c50M c50S 1) c50tr.values = true := by
  decide +kernel
theorem c50t_closed : every (GhostNGram.checkLocal c50M c50S 1) c50t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c50tl c50tr (by decide +kernel) c50tl_closed c50tr_closed
noncomputable def c50 : VerifiedNonhalting4 := ⟨c50M,
  GhostNGram.check_neverHalts c50M c50S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c50t_closed)⟩
noncomputable def c51M : Machine 4 := unpackMachine4 8996653577
noncomputable def c51tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc733cc3f33fcf3c3ff000c3c30fcc303c
noncomputable def c51tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc3e3cf800f3c08cc23334fcd3008fc2
noncomputable def c51t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c51tl c51tr
noncomputable def c51S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c51t⟩
theorem c51tl_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tl.values = true := by
  decide +kernel
theorem c51tr_closed : every (GhostNGram.checkLocal c51M c51S 1) c51tr.values = true := by
  decide +kernel
theorem c51t_closed : every (GhostNGram.checkLocal c51M c51S 1) c51t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c51tl c51tr (by decide +kernel) c51tl_closed c51tr_closed
noncomputable def c51 : VerifiedNonhalting4 := ⟨c51M,
  GhostNGram.check_neverHalts c51M c51S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c51t_closed)⟩
noncomputable def c52M : Machine 4 := unpackMachine4 15396653577
noncomputable def c52t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30f8cc2f30bc3e3334cf1f3c703c00c3c3003c7ccd
noncomputable def c52S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c52t⟩
theorem c52t_closed : every (GhostNGram.checkLocal c52M c52S 1) c52t.values = true := by
  decide +kernel
noncomputable def c52 : VerifiedNonhalting4 := ⟨c52M,
  GhostNGram.check_neverHalts c52M c52S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c52t_closed)⟩
noncomputable def c53M : Machine 4 := unpackMachine4 16676653577
noncomputable def c53t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccc230f80f100c3c30c0f0ccd
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c53t⟩
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 1) c53t.values = true := by
  decide +kernel
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 20516653577
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f3cfcf0f333cfcf3cf0ffc3f3000c3c3003c303c
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff833f30f8f3e33f8fcd33083f1fff00f13334fc2
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 1) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 1) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 21796653577
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f303cccf3cf000c3c30fcc3ff0
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3e3cf8cc203c4ccd3f34fc2
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 1) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 1) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 3878253577
noncomputable def c56t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf230f80fe30f00f100c3c30c0f0ccd
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c56t⟩
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 1) c56t.values = true := by
  decide +kernel
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 7718253577
noncomputable def c57tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fcffc303cccf3f3000c3c300cc3cf0
noncomputable def c57tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc3e3cf8cf203c4ccd3f34ff2
noncomputable def c57t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c57tl c57tr
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c57t⟩
theorem c57tl_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tl.values = true := by
  decide +kernel
theorem c57tr_closed : every (GhostNGram.checkLocal c57M c57S 1) c57tr.values = true := by
  decide +kernel
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c57tl c57tr (by decide +kernel) c57tl_closed c57tr_closed
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 8998253577
noncomputable def c58t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf23fc8c3e0cc40f100c3c30c0f0ccd
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c58t⟩
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  decide +kernel
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 14118253577
noncomputable def c59t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf230f83fe33f00f100c3c30c0f0ccd
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c59t⟩
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 1) c59t.values = true := by
  decide +kernel
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 15398253577
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccf230f80f100c3c30c0f0ccd
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 16678253577
noncomputable def c61t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf230f8cfef0f00f100c3c30c0f0ccd
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c61t⟩
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 1) c61t.values = true := by
  decide +kernel
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 20518253577
noncomputable def c62t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33f8ffe33c83f13334c3efff3c3cf3f03f000c3c30c0f00f1
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c62t⟩
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 1) c62t.values = true := by
  decide +kernel
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 21798253577
noncomputable def c63t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ff30f8ccd33c8cfe03c7cfcfff303c00c3c30f0f03f1
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c63t⟩
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 1) c63t.values = true := by
  decide +kernel
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 419213597
noncomputable def c64tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cffc303c0cf3f3000c3c300cc3cf0
noncomputable def c64tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc33cf80c3330cfcdcff00f13334c3e
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c64t⟩
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tl.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 1) c64tr.values = true := by
  decide +kernel
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 1) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 1763213597
noncomputable def c65t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3333cc3e0c34ccd33fbc3c03c40f000c3c30c0f03f1
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c65t⟩
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 1) c65t.values = true := by
  decide +kernel
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 3043213597
noncomputable def c66tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c703c00c3c3003c3c3c
noncomputable def c66tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccfe330cccdc03430dcc34c3e
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c66t⟩
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tl.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 1) c66tr.values = true := by
  decide +kernel
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 9443213597
noncomputable def c67t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3333cc3e0c34ccd33fbc3c03c40f000c3c30c0f03f1
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c67t⟩
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  decide +kernel
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 14563213597
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc333fcc3e0c34ccd33fbc3c03c40f000c3c30c0f03f1
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 15843213597
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc70f0c0f3c3000c303003c3c3c
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fccc333fbcfef30fccd30fbf0d0c34f0d3337c3e
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 17123213597
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff10c340f10fc4ff1c3c303c00c3c3003c3c3c
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffcfe330fcc330fbc3efc34ccdf334cfe
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 18403213597
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0dffc4c0d0fc4cf1f3c4ff1f0f30f0c0f3c3000c303003c00f1
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff30fc03330fc3f33f8c3ef0f8ccd3c37f0df337cfe
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 548173597
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fcc0f333c03f3cf03fc3f3000c3c3033c3ff0
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0c33e3cf8cc33f3430203c4ccd0f34c3e
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 548333597
noncomputable def c73tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff33fc03f303cccf30fc3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c73tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc33cf8c3e0cf8cc30c08fcd3008ccd03c400d0f34f02
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c73t⟩
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tl.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 1) c73tr.values = true := by
  decide +kernel
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 1) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 548653597
noncomputable def c74tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fccff00fcc0f333cc3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c74tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc33cf8003330c30230f8fcd33343cd000833e
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c74t⟩
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  decide +kernel
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 549933597
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fcc0f333c03f3cf03fc3f3000c3c3033c3ff0
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0c33e3cf8cc33f3433203c4ccd0f34c3e
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 550093597
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fccff00fcc0f333cc3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc30cf8f3e330c0f20fc8fcd33343cd0cc8c3e
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 550253597
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f03fcc0f333c03f3cf03fc3f3000c3c3033c3ff0
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc33cf80c3330c33230f83cd03c4ccd3f3433e
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 3171213597
noncomputable def c78t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3e330c0f100c3c30c0f0ccd
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c78t⟩
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  decide +kernel
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 15971213597
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f330cc3ef0fbcc33334cf1f3c703c00c3c3003c7ccd
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 9699213597
noncomputable def c80t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3333cc3e0c34ccd33fbc3c03c40f000c3c30c0f03f1
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c80t⟩
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  decide +kernel
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 10019213597
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cfc0ff3ffc0fc303c00c3c3003c3c3c
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf33cc3f3333ccfe0c34ccd30f8ffe
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 11299213597
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcfff3c3c03f3cfc0fc0ff000c3c3033c303c
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cffe33cc3f330f833e0fc4ccd0f34cfe
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 10083213597
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c40fcf3f03fc0fc303c00c3c3003c3c3c
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ccf30fccccf30f8cfe0c34ccd0f34ffe
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 11363213597
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c40fcf3f03fc3fc303c00c3c3033c3c3c
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ccf30fccccf0cf8cfe33343cd30f8ffe
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 8867213597
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f303cccf30fcfcc3cf000c3c300cc3ff0
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3fe33ccff33f34c3e3ff00f13334f3e
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 15267213597
noncomputable def c86t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e0ff8cf333f00f100c3c30c0f0ccd
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c86t⟩
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  decide +kernel
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 16547213597
noncomputable def c87t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e0ff8cf333f00f100c3c30c0f0ccd
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c87t⟩
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 1) c87t.values = true := by
  decide +kernel
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 17827213597
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f80f13337ccdf0f0cfc00c3c30c0f3cfc
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffff8cf3f3f83fe3ffbcf3
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 19107213597
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fbcfe3337ccd30f8cfcf3f303c00c3c30f0f00f1
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff33cfcf33ffbffef0cfc3f
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 8291861217
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c4f030fc0c00031f00c03030000c30030300c33030
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30037f0f100037000d0c3c730f1c03c4c0f1f03c4f0f1
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f8f0cdfc3343002f033430cd0033700cd3033730cd
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f0003f000f3003c30033c0fbf03e3000f3003
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 23651861217
noncomputable def c91t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300fcc3ec308cc2c00cc02c034ccd03c4030f0c0031c3c40c2
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c91t⟩
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  decide +kernel
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 1059861217
noncomputable def c92t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333008c3e0f340cd33373cd00340f1c3c4cf000c3c3000c700d
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c92t⟩
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  decide +kernel
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 21667861217
noncomputable def c93tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370f1003403100c3c3033c00f1
noncomputable def c93tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3ec0ccc0233343cdcf34cc2
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c93t⟩
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tl.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 1) c93tr.values = true := by
  decide +kernel
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 1) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 3811861217
noncomputable def c94t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf33cc3cf30f8ccd300b033c0370f1003403100c3c3003c40cd
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c94t⟩
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 1) c94t.values = true := by
  decide +kernel
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 8931861217
noncomputable def c95tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2d940000a0558c000028154da04d76e27368135db8b2b09aba38153b26ae8a89cec9aba2a005b26ae8a80000000060005680001802cec9aba2a0b368135db8
noncomputable def c95tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d5d19d901675746765539a6bbb359ce69aeecd67650009c5501669aeecd6ca9a6bbb35016c0001436cac0000c25000a000ecd4b39a6bbb35
noncomputable def c95tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c95tll c95tlr
noncomputable def c95trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31828000302000a0001a3953b013556d9cec04d55b6ca280003022d95574678676555d19e12ce75746765539d5d19d99ce75746764b3b013556d
noncomputable def c95trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ca28009a9bc60a0026a6cb6501357179d9404d5c5d58c01357179ce69ab9b194530000483b2a69ab9b18b39a6ae6c654e69ab9b1b0530000483
noncomputable def c95tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24065533638) c95trl c95trr
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3069246773721) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26a9ab80048000), (unpackWindows 17 3 5 0x2b18b2b139d953b1676016d39cd5399673b2a602ce76516cac60b65140028000), c95t⟩
theorem c95tll_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tll.values = true := by
  decide +kernel
theorem c95tlr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tlr.values = true := by
  decide +kernel
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c95tll c95tlr (by decide +kernel) c95tll_closed c95tlr_closed
theorem c95trl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95trl.values = true := by
  decide +kernel
theorem c95trr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95trr.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24065533638) c95trl c95trr (by decide +kernel) c95trl_closed c95trr_closed
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3069246773721) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 11491861217
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08ccd300830203c70f100c3c3000c700d
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f3f33fcc3cfc3cccf330fb03303cc3f3
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 16611861217
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff0333008c3e33cf0f1c03403100c3c3003c4ccd
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 24291861217
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c034ccd30080f100c3c3000c70f1
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33f08c3ec0cc0ff
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 1060181297
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc73f13fc70f100c40f10fc700cf3c000cc3c0030f0c00f033c3c0c
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033f3f803330fbfcd3008cfecf37ccd0f370cdc0340cd3334fcd
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 1188181297
noncomputable def c100tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0030f0f0fc3c0000cc0cc0c330000c0f03000cc3c330
noncomputable def c100tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf1333c7ccf10f3c40cf1c00c400f1c03c70cf1
noncomputable def c100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c100tll c100tlr
noncomputable def c100trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf3730cd0cf3733cd30337c0cdff3c7000d3003430cd
noncomputable def c100trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cccf8f33efccf8303e0c00800c2c0308333e
noncomputable def c100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c100trl c100trr
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c100t⟩
theorem c100tll_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tll.values = true := by
  decide +kernel
theorem c100tlr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tlr.values = true := by
  decide +kernel
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c100tll c100tlr (by decide +kernel) c100tll_closed c100tlr_closed
theorem c100trl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trl.values = true := by
  decide +kernel
theorem c100trr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100trr.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c100trl c100trr (by decide +kernel) c100trl_closed c100trr_closed
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 100181397
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1003300c00c3030f0c0031
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03000f003300cc3e3337ccd300bc3e
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 164181397
noncomputable def c102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03000f003300b00d3334c3e03c4031c0c400c00c3c30c0330f1
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c102t⟩
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  decide +kernel
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 228181397
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc034cf103c70f1f3c400cc030c3000c3030f0c0031
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03f0f8003c00f002300bccdc334ccd0008c3e
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 292181397
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc0330f8ccd3008003c3c403103c400c00c3c30c03300d
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 420181397
noncomputable def c105tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0030f030fc0c0000cf00c03030000c30030300c33030
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f10c3c730f13c3c4c0f1c00c400f1c03c7c0f1
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c337c0cd0c33730cd0033700cdc0034c00df0034c0cd
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0030000f00033000cf03e0c008303ecc0fbf03e
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c105t⟩
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tll.values = true := by
  decide +kernel
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 548181397
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1700001434b855250da12e140000a0400000032810000830ca040004292814015b2822e6000041061800000000060005680001802e14001a050b85524e86c
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x17003428ac05c49d0a2b000a6852588002ba149620001494100c002800068e000b0419a3b0a28000302000b045f0d405c4a0855d00012820c0b0adc292742
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671104053) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xe850d0a4292a4a12740068524e941104180030000), (unpackWindows 4 3 5 0x1705c280028000), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 2) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 2) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671104053) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 740181397
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c40f1c3c400c00c0c30f0c300c
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0ccc0203370cd3334c3e
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 932181397
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330ccc3ef334c0200cf00d03c70f1c030030f0c000c00c4ccd
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 1124181397
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0370f133c7cf1c03003100c3c3000300f1
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc333008c3ec334ccdf337c3e
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 1188181397
noncomputable def c110tllll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x588a90649b812440000001926d84850000535b61225d181622a40000204910000001849b603000000000000000c000005340000003000000006122460c00016228000019214
noncomputable def c110tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x50a7e78126d83d21429f9d849b60f4888a7e76126d83d21429f9c649b60f481622a48126e04911429f9c000018f4888a7e70000063d22229f9c649b60f48
noncomputable def c110tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 398754488803398212) c110tllll c110tlllr
noncomputable def c110tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x53401926dd6088a7e76126e03d21429f9e049b80f4888a7e78126e03d22229f9c649b80f4850a7e70000203d22229f9c000080f4850a7e71926e03d21429f9d849b80f48
noncomputable def c110tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x58126d85e20001429849b6127c29f88a6126d849f0001428649b6127c00014d02049b7580000535b8126dd6029f88a00000649f0a7e228649b6127c
noncomputable def c110tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 91651937066336) c110tllrl c110tllrr
noncomputable def c110tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2461773413039345480) c110tlll c110tllr
noncomputable def c110tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1584897623529f88a0000007c6401622926d84a42500000500000388d4000588000000a0d000000000003140400000122460c50100000049b603140400000126d85d415
noncomputable def c110tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x88a7e26126d828f6229f88649b60a3d50a7e26126d828f6229f88000018a3d0000056126dd88d4000016049b7623550a7e200000628f5429f88649b60a3d
noncomputable def c110tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1401396093493) c110tlrll c110tlrlr
noncomputable def c110tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x2229f8a049b80a3d50a7e26126e028f6229f89849b80a3d50a7e28126e028f5429f88649b80a3d88a7e28126d828f5429f88000080a3d88a7e200002028f6229f88649b80a3d
noncomputable def c110tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x141926d82974588a91849b811491622a48126e04524588a900000811491622a41926d84524588a91849b611491622a48126d84524588a90649b81149
noncomputable def c110tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 398754384487485769) c110tlrrl c110tlrrr
noncomputable def c110tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1452965722118818365) c110tlrl c110tlrr
noncomputable def c110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 6230382638793985) c110tll c110tlr
noncomputable def c110trlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0xa7e229b8126df6100050a02049b7d84a7e22808126df6100050a6e049b7d84001429b6126df610000148126d8297400142801926df6129f88a00649b7d84a7e229b6126df61
noncomputable def c110trllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1626e049b29d4000589b6126ca7500016202049b29d4000589b61224a7500588a49b61291b401622800204a46d00588a49b81291b400058801926ca75
noncomputable def c110trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 6230382645388397) c110trlll c110trllr
noncomputable def c110trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x50a7c00203e29d7e229f00018f8a74050a7d26d83e29d7e229f49b60f8a74a7e229b8126df8129f88a00649b7e04a7e229b6126df8129f88a02049b7e04050a7c00063e29d
noncomputable def c110trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x51926d83438000014000000d0e0000056122463439f88a7c00000060201429f49b80f8a75f88a7d26e03e29d1622850000001808000001b61224602
noncomputable def c110trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2272250455117783709) c110trlrl c110trlrr
noncomputable def c110trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 756079720595988353) c110trll c110trlr
noncomputable def c110trrll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x222a445b8126e06288a91100649b818a22a445b6126e06288a91102049b8188000589b8126d82a0000058126d8343a22a44400000201a00016202049b60a8000001b6126d852
noncomputable def c110trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x88a9110000008208050a7d26e04a76e7e229f49b8129db8050a7c00204a76e7e229f0001929db8050a7d26d84a76e7e229f49b6129db9f88a7c00204a76e
noncomputable def c110trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 22702441219008366) c110trrll c110trrlr
noncomputable def c110trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x7e229f6d849b6229f88a7c01926d88a01429f6d849b622800001401926d88a88a9116d849b820a22a44408126e08288a9116e049b8208050a7c01926d88a
noncomputable def c110trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x588a49b8126e4e229f8926d849b2b00588a0008126e4c00005126d849b2b0001620001926cad429f88000649b2b88a7e20001926cad429f8926d849b2b
noncomputable def c110trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 79146813699) c110trrrl c110trrrr
noncomputable def c110trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2461855188401971330) c110trrl c110trrr
noncomputable def c110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1478705417486) c110trl c110trr
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5601874020957) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 4 6 0x8126e06126e01926e00000206e049b02049b6d849b00649b8126d86126d81926d849b81200081249b6120001926d8489612246000006000000), (unpackWindows 12 4 6 0x1622a488a7e250a7e20001627e229f01429f00001429f88a00588a00050a000005000000), c110t⟩
theorem c110tllll_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tllll.values = true := by
  decide +kernel
theorem c110tlllr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tlllr.values = true := by
  decide +kernel
theorem c110tlll_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 398754488803398212) c110tllll c110tlllr (by decide +kernel) c110tllll_closed c110tlllr_closed
theorem c110tllrl_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tllrl.values = true := by
  decide +kernel
theorem c110tllrr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tllrr.values = true := by
  decide +kernel
theorem c110tllr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 91651937066336) c110tllrl c110tllrr (by decide +kernel) c110tllrl_closed c110tllrr_closed
theorem c110tll_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2461773413039345480) c110tlll c110tllr (by decide +kernel) c110tlll_closed c110tllr_closed
theorem c110tlrll_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tlrll.values = true := by
  decide +kernel
theorem c110tlrlr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tlrlr.values = true := by
  decide +kernel
theorem c110tlrl_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1401396093493) c110tlrll c110tlrlr (by decide +kernel) c110tlrll_closed c110tlrlr_closed
theorem c110tlrrl_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tlrrl.values = true := by
  decide +kernel
theorem c110tlrrr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tlrrr.values = true := by
  decide +kernel
theorem c110tlrr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 398754384487485769) c110tlrrl c110tlrrr (by decide +kernel) c110tlrrl_closed c110tlrrr_closed
theorem c110tlr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1452965722118818365) c110tlrl c110tlrr (by decide +kernel) c110tlrl_closed c110tlrr_closed
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 6230382638793985) c110tll c110tlr (by decide +kernel) c110tll_closed c110tlr_closed
theorem c110trlll_closed : every (GhostNGram.checkLocal c110M c110S 3) c110trlll.values = true := by
  decide +kernel
theorem c110trllr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110trllr.values = true := by
  decide +kernel
theorem c110trll_closed : every (GhostNGram.checkLocal c110M c110S 3) c110trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 6230382645388397) c110trlll c110trllr (by decide +kernel) c110trlll_closed c110trllr_closed
theorem c110trlrl_closed : every (GhostNGram.checkLocal c110M c110S 3) c110trlrl.values = true := by
  decide +kernel
theorem c110trlrr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110trlrr.values = true := by
  decide +kernel
theorem c110trlr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2272250455117783709) c110trlrl c110trlrr (by decide +kernel) c110trlrl_closed c110trlrr_closed
theorem c110trl_closed : every (GhostNGram.checkLocal c110M c110S 3) c110trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 756079720595988353) c110trll c110trlr (by decide +kernel) c110trll_closed c110trlr_closed
theorem c110trrll_closed : every (GhostNGram.checkLocal c110M c110S 3) c110trrll.values = true := by
  decide +kernel
theorem c110trrlr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110trrlr.values = true := by
  decide +kernel
theorem c110trrl_closed : every (GhostNGram.checkLocal c110M c110S 3) c110trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 22702441219008366) c110trrll c110trrlr (by decide +kernel) c110trrll_closed c110trrlr_closed
theorem c110trrrl_closed : every (GhostNGram.checkLocal c110M c110S 3) c110trrrl.values = true := by
  decide +kernel
theorem c110trrrr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110trrrr.values = true := by
  decide +kernel
theorem c110trrr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 79146813699) c110trrrl c110trrrr (by decide +kernel) c110trrrl_closed c110trrrr_closed
theorem c110trr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2461855188401971330) c110trrl c110trrr (by decide +kernel) c110trrl_closed c110trrr_closed
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 3) c110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1478705417486) c110trl c110trr (by decide +kernel) c110trl_closed c110trr_closed
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 3) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5601874020957) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 100181597
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc330f8ccd30080c3c3c403103c403c00c3c30c0f300d
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 164181597
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3300b00d3334c3ec3c403103c403c00c3c30c0f000d
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 228181597
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0340f1c3c400d00f303c00c0c30f0c0031
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc330f80c3c30c03ec334ccd300b03e
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 420181597
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3003c3c3c0f330fccc3f0f00ccc0c330f0cc00330000c0f030c0cc33330
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30034030dff3c73cf13f3c7000df33c70cf1333c700f1c00c400f1033c43cf1
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f337fccd0f334cccdf33373ccd0333430cdcc334c0cd30c37c30df03370ccd
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030c00c33ccfbf33ec030c303e0ccfbf3cdccf34f3cd0c00b333e
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197389) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 2) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 2) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197389) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 548181597
noncomputable def c115tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56df28d2f215b78000b98015b28a2e615b79a34bc82e14001a2537850006894000000006000568000180000114186000004692894
noncomputable def c115tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc2b6005f0f4b855251da1000a000f0d4002c517c350000000ca0400020c3281de151a4a3b0b850000281de140000a0405c000050d
noncomputable def c115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 791690160364) c115tll c115tlr
noncomputable def c115trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb1419a3b0a28000302000128a0c08002800068e017128a15755bc1a3455dde1403477477855251dd156f000015755bc4a3455d
noncomputable def c115trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56f149468ac05c00d1a2b56f003468ac05c5251a2b000b28d258b0adca34962c2b71a49f180029a34962c2b668d25880005251403
noncomputable def c115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3345108461510) c115trl c115trr
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3345182456893) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4a3434691a4a92880d1945114180030000), (unpackWindows 7 3 5 0x1856d5bc00b8de145c280028000), c115t⟩
theorem c115tll_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tll.values = true := by
  decide +kernel
theorem c115tlr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tlr.values = true := by
  decide +kernel
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 791690160364) c115tll c115tlr (by decide +kernel) c115tll_closed c115tlr_closed
theorem c115trl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trl.values = true := by
  decide +kernel
theorem c115trr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115trr.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3345108461510) c115trl c115trr (by decide +kernel) c115trl_closed c115trr_closed
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3345182456893) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
