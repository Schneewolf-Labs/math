import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part181
noncomputable def c606M : Machine 4 := unpackMachine4 24826373217
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf80fe0f08fc230f83f10cf433100c00f003c4cc2
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff0f0cfc30ff8ffe330f03f
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 25082245477
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fcffef3f83fefff80fe30fbc3e03c403033f0ffc0f08cfe
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 25082245497
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff03f83c230f8ffc00c0cfc03c43f3
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 122757257
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c30cf08303e003f8000d03c340f31000c000cc003c403c2
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 122757457
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0cc0fe3000f303e0cf08303e003f80f0d303c4300d03cc40030c00c000fc003c403c2
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 1466757217
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30003c33c20c0f800fe03c3400cd000c00f31003c403c2
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 14266757217
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c003f0cf08303e003f80f0d003340f31000c03030003c403c2
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 762757237
noncomputable def c613tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc03330cc333300c00c30300030c0c
noncomputable def c613tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc370f133c4f313f30331ccc40f1
noncomputable def c613tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c613tll c613tlr
noncomputable def c613trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3f0bfc230f83c23c34cc2f30b3c2
noncomputable def c613trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf3fec3f8cfe0ff80f3
noncomputable def c613tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c613trl c613trr
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c613t⟩
theorem c613tll_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tll.values = true := by
  decide +kernel
theorem c613tlr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tlr.values = true := by
  decide +kernel
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c613tll c613tlr (by decide +kernel) c613tll_closed c613tlr_closed
theorem c613trl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trl.values = true := by
  decide +kernel
theorem c613trr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613trr.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c613trl c613trr (by decide +kernel) c613trl_closed c613trr_closed
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 762757337
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13330fcc0cc430c00c000c3030f0c
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe03ccc3e33083c23f08f3e
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 762757377
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20cc40f10c34ccc00c0c0c3c30fcc
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33cf80fe03ccc3e0f08fc200f833e
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 762757477
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff08303e00f0833c203f080f31003c433fc000c030fc0fff00f0d
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc0ffe0fff8fffe00ff833fe003f830fe3c3f8f3fe
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 762757537
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffc0cc40f103f0cfc00c03f030f03fc
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ff80f330f80fe33083c23f08cfe
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 762757577
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ff80f330f83c23f080fe0c3433103c4cfc00c0c3c3ff0cc2
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 2106757217
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f303f803f3cc0f833c20c0f800fe0c334c0f103c340f31000c30030003c403c2
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 14906757217
noncomputable def c620tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc4cf310fcc40f31000c03030cc0c30f31
noncomputable def c620tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03373f0d00334cf0dc03c40f0dc3c343f0d
noncomputable def c620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c620tll c620tlr
noncomputable def c620trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf0833c2ccf0b03c20c33730cd00f08c3c2
noncomputable def c620trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc003fc00ff03f3003fb00fe00fccc3f3
noncomputable def c620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c620trl c620trr
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c620t⟩
theorem c620tll_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tll.values = true := by
  decide +kernel
theorem c620tlr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tlr.values = true := by
  decide +kernel
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c620tll c620tlr (by decide +kernel) c620tll_closed c620tlr_closed
theorem c620trl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trl.values = true := by
  decide +kernel
theorem c620trr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trr.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c620trl c620trr (by decide +kernel) c620trl_closed c620trr_closed
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 8506797217
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0830d3c37c023cc40f100c0c310cc4c0d
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf80fe00cffc2f3083c23f08c3e
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 21306797217
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00bf02303430d3c34f3103c4c3100c00f00cc43f1
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f33f83fe3ff8c3e3cf8fc2f3083c2ff080fe
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 16698813297
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f8c0ffcc0f833c20c0f800fe03ff400f103cf433cc000c033f003cc403c2
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 20538813297
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c4ccc00c0cf03fc0fcc
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc3e33083c23f080fe
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 21818813297
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4cc233c4ff10cf4fcc0cc4ff000c0cf033300f1
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3ffbffec0fccfef3fbc3e3f08c3e03f83fe
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 23098813297
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c4ccc00c0cf03fc0fcc
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc3e33083c23f080fe
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 10298813497
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0cc40f10cf4cfc00c0cf03fc0ffc
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cf3e0f08fc230f80fe
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 16698813497
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff08303e0cf080ffd00f080fc2003c43ffc03cc43ff0000c033f00cff00f3d
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffffffe0fff8fffe3c3fcf3fefcffbf0fe003f8f0fe0cff80ffe
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 20538813497
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c4cfc00c0cf03fc0ffc
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcc3e33083c23f080fe
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 23098813497
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33080f10cf43fd33f0ffc00c0cf03fc0331
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3ffbc3ff3fccfe3f08c3e03f83fe
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 14266837217
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fd03cf4c0fd0c3f40f31000c0f030fc0c000f1
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f0cf0f303f3c0fc303efc3f403c20cf0800fe
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 762837237
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf330ccf3303ccc033c0c00c303000300cc
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf4cf1f3c433dfcc40f10cc73313cc70f1
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c632tll c632tlr
noncomputable def c632trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbfc230fbc3e0f0b3c2fcf4cc2f308fc2
noncomputable def c632trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3cff8ffe33fbcfe0ffbffe
noncomputable def c632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c632trl c632trr
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632trl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trl.values = true := by
  decide +kernel
theorem c632trr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trr.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c632trl c632trr (by decide +kernel) c632trl_closed c632trr_closed
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 762837337
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331fc33cccff33c0c00c000c3030f0c
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33cf80fe33ccfc20cf4cc20f08c3e
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 762837377
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc0fe33ccc3e0f08fc23cf833d0cc40f1f330030f033f0cff30cc2
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 762837477
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff08303e00f0833c203f080f31003c4f3fc000c0f0fc3fff00f3d
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc3ff30fff8fffeffff8f3fefcffbf0fe003f8f0fe0cff80ffe
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 762837537
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff033133f3cfc00c03f0f0f03fc
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3fe3ff8cf330f80fe33083c23f08cfe
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 762837577
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33080f10cf7ffc00c3c3cf3f0331
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccffe33cccfe3f08c3e03f83fe
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 14906837217
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f3fc0fc303e00f0833c2003f80f3d3c3f40f31000c3f030003c7f0fd
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 122877457
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f080f3d00f0833c2003c433f1000c00f3c03cc43ff1
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc303ff83ffe3fff833fe0c0f800fe3c3f8f3fe
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 1594877217
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf083f10cf4cc20fc033100c033003c00f1
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3ff80c3003ccfe30f8f3e03f83fe
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 762877237
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3308cf10cc40f13fc73f0303333000c3030c3c0f0c
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff80f3f3f83fe3ffbf3e03fbc3e3f08c3e3cf8cfe
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 762877257
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c233fc40f3d00f0800f1000c03f0c03cc4c3f1
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cccffecfff8c3fe0c0f800fecc3fb33fe
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 762877457
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f080f3d00f0833c2003c4f3f1000c03f3c03cc4fff1
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc3ffe3fffbfffe3cffbf3fe0c0f800fefc3f80ffe
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 2234877217
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c23f0833d33c4ff1330b3f00cc733000c3030c3c00f1
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f3ffbffe03cccfef3fbf3ef0f8f3e03f83fe
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 187045217
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccfe0ff8ffe0f08c3e00c00f10fc40fe
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 1595045257
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00cf003f80f0300f0c300200f080031000c0000c003c4303e
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 2875053217
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf003f80f0300f0c03c2000c000f100034303e
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 14395045277
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03f8000330f08303e003f8c00200f0800f1000c0300cc03c703c2
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc03fc03c3c0f0cc3c3c3c0ccf033000c300303c0c3f03
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 2) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 2) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 14395045297
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fe0000cc3c20c0f800fec03c403c2000c0300c003c703c2
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ff03c330f0c00ff33c0c3f033000c0f03c3c0c03c3
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 2) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 14395045337
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc00fe03c0c03c3003c403c2000c0000c0c030303e
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 14395045497
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fe0000fc3c20c0f800fec03c403c2000c0303c003c703c2
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc03fc03c3c0f0fc3c3c3c0fcf03f000cf00303c0cff03
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 2) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 14395045537
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff10cff00ffc0fff000fc0c3f00ff0000c003f00c0f003fc
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff00f0c0fc3003fc0ffe0fff800fe03f08303e0cff80f03
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 2) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 14395045577
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff003f80f0300f0c03c2000c0303c003c4303e
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 14395045597
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff003f80f0300f0c03c2000c0303c003c4303e
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 15867045217
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0bcc20f08f02300bc02fc0bcf1fcc40f1f0c403000c4c313cc7ff1
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff0fcf3f00ffffe0c0cc3f0ff8cfef3fbf3ef0f8f3e03f8ffe
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 763053477
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff833333f8c3e03f83fe0f343fc03c4ff000c0cf003f03c2
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 5883061217
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0330cccc3e30083c203f80cd03c400d3fc003030c0cf000c43cd
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 18683061217
noncomputable def c658tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40031c00c733f0000c0f0300cfc0f3f0
noncomputable def c658tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3403cdc0f3700cd00034c00d0033430cd
noncomputable def c658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c658tll c658tlr
noncomputable def c658trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fb03c230f083002c3f34cfcd0ff3403c2
noncomputable def c658trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00fc3f33000ff0f33c03f8303303ccccf33
noncomputable def c658tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c658trl c658trr
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c658t⟩
theorem c658tll_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tll.values = true := by
  decide +kernel
theorem c658tlr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tlr.values = true := by
  decide +kernel
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c658tll c658tlr (by decide +kernel) c658tll_closed c658tlr_closed
theorem c658trl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658trl.values = true := by
  decide +kernel
theorem c658trr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658trr.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c658trl c658trr (by decide +kernel) c658trl_closed c658trr_closed
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 2) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 3323077217
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c400d0334ff000c0c3033c0031
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0330f08c3e03f8333
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 5883077217
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf00ccc3e03f83330f340f10334cf000c0c303fc03c2
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 16123077217
noncomputable def c661tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf13fc70f1f0c40f133c4ff0ffc0cf000c0c30f3c0c31
noncomputable def c661tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2ff083c2ff37c02cf083cdcf370cd30340cd3334fcd
noncomputable def c661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c661tll c661tlr
noncomputable def c661trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33333ccf0333ffbffe0ccfcfe0ffb0fef0f80fe33fb3fe
noncomputable def c661trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3fffcfc0ffc3fc33fccfcc3f00ff03ff0fcf3f
noncomputable def c661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c661trl c661trr
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c661t⟩
theorem c661tll_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tll.values = true := by
  decide +kernel
theorem c661tlr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tlr.values = true := by
  decide +kernel
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c661tll c661tlr (by decide +kernel) c661tll_closed c661tlr_closed
theorem c661trl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661trl.values = true := by
  decide +kernel
theorem c661trr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661trr.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c661trl c661trr (by decide +kernel) c661trl_closed c661trr_closed
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 18683077217
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3730cd3c337f0cd0cfc000f1000c0f030fc0c030cd
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03f3c0fc30fffc0cc0f330c0f800fecc0ccc03f
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 763133237
noncomputable def c663tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccc0030c0ccf0330f3f0000c033f0ccfc3f3f0
noncomputable def c663tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff70ffd33ff700f13cf33f3cc003c40ffd
noncomputable def c663tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c663tll c663tlr
noncomputable def c663trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfe30f0bc3c20c0f803c2cfff4fffdffff703c2
noncomputable def c663trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccf3f333fccfcf3303ccf0f3333ccc3f33
noncomputable def c663tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c663trl c663trr
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c663t⟩
theorem c663tll_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tll.values = true := by
  decide +kernel
theorem c663tlr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tlr.values = true := by
  decide +kernel
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c663tll c663tlr (by decide +kernel) c663tll_closed c663tlr_closed
theorem c663trl_closed : every (GhostNGram.checkLocal c663M c663S 2) c663trl.values = true := by
  decide +kernel
theorem c663trr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663trr.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c663trl c663trr (by decide +kernel) c663trl_closed c663trr_closed
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 2) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 763133477
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080f10ff4cfc00c0cf03fc0ffc
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefffbcfef0f80fe33f83fe
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 5883141217
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f7303dfc0f7c0fd3c0c7f031000c330300cfc000f1
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00ff00cc0f333c03c303e03ff7f00200f0800fe
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 2) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 18683141217
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd3fc3c3100c3c3033c00f1
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cc33330fcc3efff7c020f080fe
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 3323157217
noncomputable def c667tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1c0c40f1c3c4ff0ffc0cf000c3c30f3c0031
noncomputable def c667tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f0bffd30083c20ff73fdc3f4cfdf3f4ffd
noncomputable def c667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c667tll c667tlr
noncomputable def c667trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff3330cc333cccc3fecffb0fe30f80fe33f8ffe
noncomputable def c667trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0c3f30fc03cc0ff03cf0f
noncomputable def c667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c667trl c667trr
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c667t⟩
theorem c667tll_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tll.values = true := by
  decide +kernel
theorem c667tlr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tlr.values = true := by
  decide +kernel
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c667tll c667tlr (by decide +kernel) c667tll_closed c667tlr_closed
theorem c667trl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667trl.values = true := by
  decide +kernel
theorem c667trr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667trr.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c667trl c667trr (by decide +kernel) c667trl_closed c667trr_closed
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 5883157217
noncomputable def c668tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfdc03f7f3f0003c700f10cfc333f0000c03030cc0c0f3f0
noncomputable def c668tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c2c0f0b3ffd3fff7fffd33ff7cffdf03f40ffdc3ff43ffd
noncomputable def c668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c668tll c668tlr
noncomputable def c668trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf330fccc0f33c3ccccf33c03f80033f0f08303e003f8c033
noncomputable def c668trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cffcf3fc0cf0cf3f33cf0c03f300f3fccfff33c003cc0cf
noncomputable def c668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c668trl c668trr
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50114) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c668t⟩
theorem c668tll_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tll.values = true := by
  decide +kernel
theorem c668tlr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tlr.values = true := by
  decide +kernel
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c668tll c668tlr (by decide +kernel) c668tll_closed c668tlr_closed
theorem c668trl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trl.values = true := by
  decide +kernel
theorem c668trr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trr.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c668trl c668trr (by decide +kernel) c668trl_closed c668trr_closed
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 2) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50114) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 16123157217
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdfff7c3d33f7cfd3fc3c3100c3c3033c00f1
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfff0cc3330f08c3e03f8c3f
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 18683157217
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c233f7cfd0ff4ff000c3c3033c00f1
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f03fbc330ccccff
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 763197237
noncomputable def c671tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9b01b55649da606d7301365000dd549d940037552cad0000d34000000006015ad0000180001206d726136981b5cc0
noncomputable def c671tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26cdae7b3400000032810000dae7a95339b6b9b749cec06d5590004b6b9b740266dae6dd2739b6b9b74
noncomputable def c671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321509541220) c671tll c671tlr
noncomputable def c671trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x276501b586a00000036a5acad000dabe4d9406d61a8002800068e9cecdae7b36cad00037e9000006d4c095a7800068e
noncomputable def c671trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ce75cf676c099d73d9db4ce75cf676e73b36b09ab00015cf520c09b36b09ab4cecdac26ac004d73d9db
noncomputable def c671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57304195) c671trl c671trr
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321565134541) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x6d7206d40068000), (unpackWindows 11 3 5 0x1656a73b2676026d39cd33981339d949b280048000), c671t⟩
theorem c671tll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tll.values = true := by
  decide +kernel
theorem c671tlr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlr.values = true := by
  decide +kernel
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321509541220) c671tll c671tlr (by decide +kernel) c671tll_closed c671tlr_closed
theorem c671trl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trl.values = true := by
  decide +kernel
theorem c671trr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trr.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57304195) c671trl c671trr (by decide +kernel) c671trl_closed c671trr_closed
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321565134541) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 763197477
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c43fd0f08cfc00c0cf03fc0ffc
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfffe0ccc3fe03f8cfef3f8ffe
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 827045217
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83330ff8cfef3f8ffef0f83c230f8cf100c00f13fc40fe
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 2235045257
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fb00fec0f0bc3c20c0fb00f10c00b0031000c3c00c003c403c2
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33ff3f30003f000fffccc33f3c3ccfcf333fccf33f3
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 8635045237
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e33c4ff10f08c0c3c330f000c3030cfc00f1
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3ccf33fcfc0f3ffbffe33fbcfe0ff8333
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 8635045257
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f803c20cf0800f1000c00c300cc30c0f1
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c33f303c3cc0fe0f0fb3c3e003f80f33
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 8635045337
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33cff30ccccf3f03cf3e0f08c3e3c300300030c0c03c40fe
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 8635045377
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83c200f80f100c0c0c3c300c2
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cff303f833333cfc0f
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 8635045397
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c00f33ccff3f03c0fe30f8f3e03c40303030f0c0f08333
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 8635045457
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf08c3effc40f1f3c7c0230c4f3cfcf0c3c00c003cf0f3c31
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cc0f33ccff3f03cffefffbcfe03f8cfe0ff8333
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 8635045477
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0bfc23c0bf02f3080f13008c3c00c003c3cf3c02
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3cff3003c3333cf80fe33ccc0f
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 8635045537
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf83f10f08c3e3cf00fc00c03f030f00f1
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0ccccf333f83fe3ff8ff3
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 8635045577
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf3fcc33333cfc0f3cf83c230f8f3c00c0c3c03c40fe
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 8635045597
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf83c230f8f3c00c033030f00f1
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c0cff33fc0f0ccccf33fcff0f
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 15035045277
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0ff3c0cff03303ccc03c20c0f800f1000c3f00cf000800fe
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 15035045297
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f33c3fff033cc0ccf03303ccc303e003f800f1000c3f00c00f0bc033
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 2) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 15035045337
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0ff0c0f800fe03ccff00c003c4300c000c0000c3c03003c2
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 2) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 15035045377
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f8f03e00f0bffcc003c40fc2ff333ff0cfc333fc0c000c3f00cfcc33f3cc
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffcffff3c3fc33f30ffccfcff00ff830fe0f3f8ff3e3f0f8f33e003f80f33
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 2) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 15035045497
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3fff03303ccc33f300f08303e000c3f03c003c400fe
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 2) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 15035045537
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffc003c43ffcfcff00ffc3fff3f0fc0cff3f03c000c00ff03c3f0f3fc
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffc3ff303ccc33f33c3fc33fe03ff8303e00f080fc2003f83ffe
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 2) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 2) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 2) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 15035045577
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfe3c3f803c203f08303efcff3fffc000c3f03cfc3f000f1
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffc3ff33c3fcf3ff3fff80f333cff80ffe0fff833f3
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 2) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 2) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 15035045597
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff003f80f330cfcc03c2000c3f03c003c4303e
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 21435045237
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303e30f0bc3c200f0800f1c03c703c23cf3033ccccf30c0cc000c3000cf0333f3cc
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fffcfccf0ffccfcfff330cfccf3f3cfccfcf330fccf0f33c03f80f3333cccff33
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 21435045277
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333e3cfb03e0f08fc230f80f10fc4ccc00c00f03f30cc2
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc33f3fcfc3ffcfcffe0ccc3fec3f8cfecff8cf3
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 21435045337
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcff30ccccf3f0fcf3e0f08c3e3f300300c30ccc03c40fe
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 21435045377
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf83c230f80f100c0ccc3f300c2
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fcff303f833333cfc3f
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 21435045397
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83c230f8f3e3f300f100c00f033303f1
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc33ffcffcff33ccff30ff8ffe0ccfc3f
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 21435045477
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe30fbc3e03f80f100c0cfc3ff03c2
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc3330ff8ffefff8cf3
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 21435045537
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c43f10f083fc00c03f033f0ffc
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3fcfc3ff3fc33333f83fe3ff8cf3
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 21435045577
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3fcc33333cfc3f03f83c230f8ffc00c0cfc03c43fe
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 21435045597
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0fc43c230f8ffc00c03f033f00f1
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0ffcff0ffccf30ff8ffe0cccff3
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 123397257
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f800330f8ff2ffc80fe0fcb0f1c037ccc00c0ccc03c73f2
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 315397257
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f800330f8ff2ffc80fe0fcb0f1c037ccc00c0ccc03c73f2
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 955397257
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03330cc0feffc8c3ec3fb3f2c0343f203c40303333cccc3c4ff2
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 1147397257
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f803330f8ff2ffc80fe0fcb0f1c037ccc00c0ccc03c73f2
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 123437257
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300dc3340f133c4ff1cfc0ccc00c3030c3c0fcc
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc033c0c3fe3ffbffe03f8cfe0fc8c3ef0fbcfe
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 315437257
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb00d0fc80f100c0cccf3330f1
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300f0feffc8c3e03f8003
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 955437257
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f80fe30cf00d00c0ccc03c43f2
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 1083437257
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30dcc343f1003700d3330fcc00c00f003300f1
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333ccc3fe3ff80333cf80fecf343f230f8cfe
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 1147437257
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc33330f8f3e03fb30d03340f100c0cccc0343f2
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 1211437257
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc3e03fb00d00c0ccc03c43f2
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 315477257
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c003c00c0feffc8c3ec3fb3f2c0f43f203c40303333cccc3c4ff2
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 507477257
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0303fb0feffcb3f23fc8c3ec0f70f100f7ccc00c0ccc03c43f2
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 955477257
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c3f8c3330f8ff2ffc80fe0fcb0f1c0f7ccc00c0ccc03c73f2
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 1083477257
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c4ccc00c00ccc333ccc
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fbff20fcb3f23fc8c3e
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 1211477257
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c3330f8ff2ffc80fe0fcb0f1c0f7ccc00c0ccc03c73f2
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 187517257
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc3e03fb03d00c0ccc03c43f2
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 443517257
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30fc8c3e03f80f100c030c333303d
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 571517257
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cf40cf2f00f4ccf1300f4c33d003c43ccc3f33030cc000c0330c3c330c0f1
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30cfcc30c30c0cfe333f8f0c3003f8333ecccfb303e0cfc8303e00cf8c0fe
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 891517257
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ec3f73fd0fc80f100c0ccc3f3303d
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfffe33cc3fe03f8cfef3f8ffe
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 1083517257
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f43f1c0f40fd0f30fcc00c03f033300f1
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccffe33cc3f303f8cfecff43f230f83fe
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 1147517257
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc0f70fd0ff40f100c0ccc3f303f1
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3fe30f80fe33f8ffe
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 1211517257
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc0fe0fc8c3e0ffb03dc3f4fcc00c0ccc03c73fd
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 2619397277
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cd03c70f1c334cccf333c3000c0c30f030031
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03c0fec0f8c3ec3fb3f23fcbcf230c8cf20fcbff2
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 15419397277
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cd03c70f1c334cccf333c3000c0c30f030c31
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fc0fec0f8c3ec3fb3f23fcbcf2f0c8cf20fcbff2
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 123437277
noncomputable def c726tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33c0c3333cccc3c03f000c0c3003c33f0
noncomputable def c726tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032ffc40cdc3373f103c70f10fc4ff1
noncomputable def c726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c726tll c726tlr
noncomputable def c726trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fec0f8c3e03f8ff2f3c83f2cfcbff2
noncomputable def c726trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0cffef3f83fecffbffe
noncomputable def c726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c726trl c726trr
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c726t⟩
theorem c726tll_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tll.values = true := by
  decide +kernel
theorem c726tlr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tlr.values = true := by
  decide +kernel
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c726tll c726tlr (by decide +kernel) c726tll_closed c726tlr_closed
theorem c726trl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726trl.values = true := by
  decide +kernel
theorem c726trr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726trr.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c726trl c726trr (by decide +kernel) c726trl_closed c726trr_closed
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 187437277
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203370cdc0cbccc03c7c0c00c0c3033330f1
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0f0fe0c0f303c0f8c3ecfc8ff2ffc80fe
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 251437277
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb0cdc3c40cdc0c8cccf330c0c00c0c30f0300f1
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c30303fb0fecc0fff2c0fb3f2f3c83f23fc8c3e
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 443437277
noncomputable def c729tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x176d80718d004b638c634012d80718d0000f4626cf0f2d80038d03cb601c63400038e8c92c000f1a324b0000468c18000000000601763800018000011a324700038009b3c
noncomputable def c729tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2438c69b40790e31a6d0001460ca04ebb0003a1d01e401c69b40758000b6401d71a32d90f2dc6318d05db638c634012dc6318d05db718c63400000003281
noncomputable def c729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1043020847312) c729tll c729tlr
noncomputable def c729trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7b468cca601e401d36c80005189796000b1a31238000000979601ec0003298000012f3820000c4bce08ebb4631a6d002518c69b40794631a6d3aec0000e08002800048e
noncomputable def c729trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d601d196c075c63465b000e38d192c000463464b000f18d192cebb4634db2000e00657680094634db201e438d36c8ebb0e34db201e518d36c8003d1995da
noncomputable def c729tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2430815666) c729trl c729trr
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1012284988013) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118d071a00748c6238c4038c68ca31200240018000), (unpackWindows 6 3 5 0xebb00f2002403ac0038000), c729t⟩
theorem c729tll_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tll.values = true := by
  decide +kernel
theorem c729tlr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tlr.values = true := by
  decide +kernel
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1043020847312) c729tll c729tlr (by decide +kernel) c729tll_closed c729tlr_closed
theorem c729trl_closed : every (GhostNGram.checkLocal c729M c729S 2) c729trl.values = true := by
  decide +kernel
theorem c729trr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729trr.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2430815666) c729trl c729trr (by decide +kernel) c729trl_closed c729trr_closed
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 2) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1012284988013) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part181
