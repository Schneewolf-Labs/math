import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c599M : Machine 4 := unpackMachine4 20523113437
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0bfcd300bc023337ccdf3f00c10f04fcd
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e03fbc3e0cf8f3eff0803e330bcc23f08c3e
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803ff3f83fe3ff8c3f
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 20523185437
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd30083c1f3f00c133f7c3c03f00f000c3c3030f0cfc
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f3ffbffe00fccfef3fbc3e00f8c3e03f83fe
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 20523193437
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f43c133f7ffc0ff0ffc0304cfcf0f00fc0fc0030f0c00f030f3cfc
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3ffff803ff0fc3fe33fbcfef0fbc0200f8c3e03f8ffe
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 20523049457
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c13f04cc103070c10f04cf003f00f000c3030c3c30fc
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0fcc3f03fb0fe00fc03ec0f8c020f373cdf008c3e
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 20523105457
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc3ef00803e03f83c130340fc00c00f00304c02
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 20523113457
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc3ef00803e03f83c130340fc00c00f00304c02
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 20523185457
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fcc3ef00803e03f83c130f40fc00c00f00304c02
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 20523193457
noncomputable def c606tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff00fc00c00f00fc0cfc
noncomputable def c606tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008ffdfff4cfd0f04c3df0f7cfd
noncomputable def c606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c606tll c606tlr
noncomputable def c606trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffef3f83fe3ff80fe00f8c3ef0f8cfe
noncomputable def c606trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c606trl c606trr
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c606t⟩
theorem c606tll_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tll.values = true := by
  decide +kernel
theorem c606tlr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tlr.values = true := by
  decide +kernel
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c606tll c606tlr (by decide +kernel) c606tll_closed c606tlr_closed
theorem c606trl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606trl.values = true := by
  decide +kernel
theorem c606trr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606trr.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c606trl c606trr (by decide +kernel) c606trl_closed c606trr_closed
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 20523041477
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f00f8c3e03f83c130080fc00c00f00307c02
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 20523041497
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f00f8c3e03f83c130080fc00c00f00307c02
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 20523041537
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf04c023ff3ffc0304cfcf3f03f000c00f003f03fc
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f3ffbffe00fccfef3fbc3e00f8c3e03f83fe
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 20523041557
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f00f8c3e03f83c130080fc00c00f00307c02
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 20587041577
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0803e0f04c02f008cfcf3f03f000c00f003f00c1
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffffe0c0c03ff3f83fef0f80fe33f8ffe
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 20651041577
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c200f83c1300bc0233f3cfc00c00f003f00c1
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffffe0c0c03ff3f83fef0f80fe33f8ffe
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 20715041577
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0803e300bc02030bcfc03040fc00c00f033f03c1
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffffe0c0c03ff3f83fef0f80fe33f8ffe
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 20779041577
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e0f08c02f00803e0304cfcf3f03f000c00f003f03c1
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcc3f0f0c03ff0ffffe0c0c3fe33fbcfe3ff80c3
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 20907041577
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080c10f04cfc00c00f003f3cfc
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8fc2ff0bcc23c0bf0233083c2
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c615tll c615tlr
noncomputable def c615trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbf3ef0f833e3cf80fe
noncomputable def c615trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ffff830300ffc3f
noncomputable def c615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c615trl c615trr
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615trl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trl.values = true := by
  decide +kernel
theorem c615trr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trr.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c615trl c615trr (by decide +kernel) c615trl_closed c615trr_closed
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 20971041577
noncomputable def c616tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200040c10f04cfc00c00f003f3cfc
noncomputable def c616tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc2f3083c23f0bf02f0083023c08cc2
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c616tll c616tlr
noncomputable def c616trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c616trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ffff80030c0cc3f
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c616t⟩
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tll.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tlr.values = true := by
  decide +kernel
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616trl.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616trr.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 21035041577
noncomputable def c617tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203043c10008cfc00c00f003f3cfc
noncomputable def c617tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8fc2ff0bcc23c0bf0233083c2
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c617tll c617tlr
noncomputable def c617trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfe0ffbf3ef0f833e3cf80fe
noncomputable def c617trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f000c30300ffc3f
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tll.values = true := by
  decide +kernel
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tlr.values = true := by
  decide +kernel
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617trl.values = true := by
  decide +kernel
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617trr.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 21099041577
noncomputable def c618tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203043c13008cfc00c00f003f3cfc
noncomputable def c618tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbfc200f83c2fc08cc2f308fc2
noncomputable def c618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c618tll c618tlr
noncomputable def c618trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffbcfe0ff80fe0cf8f3efcf8cfe
noncomputable def c618trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f000c30300ffc3f
noncomputable def c618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c618trl c618trr
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c618t⟩
theorem c618tll_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tll.values = true := by
  decide +kernel
theorem c618tlr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tlr.values = true := by
  decide +kernel
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c618tll c618tlr (by decide +kernel) c618tll_closed c618tlr_closed
theorem c618trl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618trl.values = true := by
  decide +kernel
theorem c618trr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618trr.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c618trl c618trr (by decide +kernel) c618trl_closed c618trr_closed
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 21291041577
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc8040990299bb402657a66ed00020299bac000000006000005e1b18000000365e400025e99bac
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x803656f8000533781222fa0002868002000058e00006cbc804004d33794101160000c080025e1b58e
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70660609) c619tll c619tlr
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4c9b9bd33dd3268014cf701179bd33dc0020006caf00019bc120c00066f0da7011600533dd326e6f4ee60116001bb993268014ee602640a65b78004d33784a937a000294a4ded337a5202657a65b78045e6f0eee
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600980027970) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f0dde990532036699be6f400299bc00030000), (unpackWindows 6 3 5 0x99264d011600240020000), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70660609) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600980027970) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 21355041577
noncomputable def c620tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080c10f04cfc00c00f003f3cfc
noncomputable def c620tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8fc2ff0bcc23c0bf0233083c2
noncomputable def c620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c620tll c620tlr
noncomputable def c620trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbf3ef0f833e3cf80fe
noncomputable def c620trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ffff833300ffc3f
noncomputable def c620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c620trl c620trr
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c620t⟩
theorem c620tll_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tll.values = true := by
  decide +kernel
theorem c620tlr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tlr.values = true := by
  decide +kernel
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c620tll c620tlr (by decide +kernel) c620tll_closed c620tlr_closed
theorem c620trl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620trl.values = true := by
  decide +kernel
theorem c620trr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620trr.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c620trl c620trr (by decide +kernel) c620trl_closed c620trr_closed
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 21419041577
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3ef0083c130083c2fff3cfc3ff00fc00c00f033f00c1
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff30fcff300ffc3f0cccffefffbcfe03f8cfe0ff8cf3
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 21547041577
noncomputable def c622tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080c10f04cfc00c00f003f3cfc
noncomputable def c622tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8fc2ff0bcc23c0bf0233083c2
noncomputable def c622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c622tll c622tlr
noncomputable def c622trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbf3ef0f833e3cf80fe
noncomputable def c622trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ffff833300ffc3f
noncomputable def c622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c622trl c622trr
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c622t⟩
theorem c622tll_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tll.values = true := by
  decide +kernel
theorem c622tlr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tlr.values = true := by
  decide +kernel
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c622tll c622tlr (by decide +kernel) c622tll_closed c622tlr_closed
theorem c622trl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622trl.values = true := by
  decide +kernel
theorem c622trr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622trr.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c622trl c622trr (by decide +kernel) c622trl_closed c622trr_closed
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 21611041577
noncomputable def c623tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080c10f04cfc00c00f003f3cfc
noncomputable def c623tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8fc2ff0bcc23c0bf0233083c2
noncomputable def c623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c623tll c623tlr
noncomputable def c623trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbf3ef0f833e3cf80fe
noncomputable def c623trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ffff833300ffc3f
noncomputable def c623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c623trl c623trr
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c623t⟩
theorem c623tll_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tll.values = true := by
  decide +kernel
theorem c623tlr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tlr.values = true := by
  decide +kernel
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c623tll c623tlr (by decide +kernel) c623tll_closed c623tlr_closed
theorem c623trl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623trl.values = true := by
  decide +kernel
theorem c623trr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623trr.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c623trl c623trr (by decide +kernel) c623trl_closed c623trr_closed
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 21675041577
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203043c13008cfc00c00f003f3cfc
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8fc2ff0bcc2fc080c233083c2
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3fbf3ef0f833e3cf80fe
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ffff833300ffc3f
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 21739041577
noncomputable def c625tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203043c13008cfc00c00f003f3cfc
noncomputable def c625tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbfc200f83c2fc08cc2f308fc2
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c625tll c625tlr
noncomputable def c625trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffef3f83fe3ff80fe0cf8f3efcf8cfe
noncomputable def c625trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f03cc3f300ffc3f
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c625t⟩
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tll.values = true := by
  decide +kernel
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tlr.values = true := by
  decide +kernel
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625trl.values = true := by
  decide +kernel
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625trr.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 20587041597
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc0fe00f8c3e0f0c3c130080fc00c00f00307c02
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 20715041597
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30fc0fe00f8c3e0f0c3c130080fc00c00f00307c02
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 20779041597
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef00803e0f07ffc0304c020ff0cfcf3f03f000c00f003f0ffc
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff03fcc3ff0fc3ff0f0cffefffbcfe03f8cfe0ff803f
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 20907041597
noncomputable def c629tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffc0fc00fc00c033003c0cfc
noncomputable def c629tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbcc23f0bfc23c0bf020f04c02f008cc2
noncomputable def c629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c629tll c629tlr
noncomputable def c629trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c629trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcfc3ff3ffc33f00fcc3ff0fcf3f
noncomputable def c629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c629trl c629trr
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c629t⟩
theorem c629tll_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tll.values = true := by
  decide +kernel
theorem c629tlr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tlr.values = true := by
  decide +kernel
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c629tll c629tlr (by decide +kernel) c629tll_closed c629tlr_closed
theorem c629trl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629trl.values = true := by
  decide +kernel
theorem c629trr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629trr.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c629trl c629trr (by decide +kernel) c629trl_closed c629trr_closed
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 20971041597
noncomputable def c630tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc040c13ff3ffc0004cfcf3f03f000c00f003f03fc
noncomputable def c630tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c23f080c2330bcc20c08f020008c02f00bf02
noncomputable def c630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c630tll c630tlr
noncomputable def c630trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffbffe33fbcfe0ff8f3efcfbc3e00f8c3e0cf80fe
noncomputable def c630trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcf3ffcfc3ff30ffc3f0c0c3c300fc33f
noncomputable def c630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c630trl c630trr
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c630t⟩
theorem c630tll_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tll.values = true := by
  decide +kernel
theorem c630tlr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tlr.values = true := by
  decide +kernel
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c630tll c630tlr (by decide +kernel) c630tll_closed c630tlr_closed
theorem c630trl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trl.values = true := by
  decide +kernel
theorem c630trr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trr.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c630trl c630trr (by decide +kernel) c630trl_closed c630trr_closed
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 21035041597
noncomputable def c631tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffc03f0cfc00c00f00fc3cfc
noncomputable def c631tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbcc23f0bfc23c0bf02300bc020c08cc2
noncomputable def c631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c631tll c631tlr
noncomputable def c631trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c631trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcffff0fc33f0f0c03f30fcf3f
noncomputable def c631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c631trl c631trr
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c631t⟩
theorem c631tll_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tll.values = true := by
  decide +kernel
theorem c631tlr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tlr.values = true := by
  decide +kernel
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c631tll c631tlr (by decide +kernel) c631tll_closed c631tlr_closed
theorem c631trl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trl.values = true := by
  decide +kernel
theorem c631trr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631trr.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c631trl c631trr (by decide +kernel) c631trl_closed c631trr_closed
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 21099041597
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffc03f0cfc00c00f00fc3cfc
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8fc2ff0803efc08cc2300bc023c0bcc2
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c632tll c632tlr
noncomputable def c632trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c632trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcffff0fc33f0f0c03f30fcf3f
noncomputable def c632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c632trl c632trr
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632trl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trl.values = true := by
  decide +kernel
theorem c632trr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trr.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c632trl c632trr (by decide +kernel) c632trl_closed c632trr_closed
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 21227041597
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00803e0f07ffc0304c020ff0cfcf3f03f000c00f003f0ffc
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fc03f30fc3fffff83fe3ff8cfef0f80fef3f83f3
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 21355041597
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00803e0f07ffc0304c020ff0cfcf3f03f000c00f003f0ffc
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fc03f30fc3fffff83fe3ff8cfef0f80fef3f83f3
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 21419041597
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef00803e0f07ffc0304c020ff0cfcf3f03f000c00f003f0ffc
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0fc3ff0fccffefffbcfe03f8cfe0ff803f
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 21547041597
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00803e0f07ffc0304c020ff0cfcf3f03f000c00f003f0ffc
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fc03f30fc3fffff83fe3ff8cfef0f80fef3f83f3
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 21611041597
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00803e0f07ffc0304c020ff0cfcf3f03f000c00f003f0ffc
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fc03f30fc3fffff83fe3ff8cfef0f80fef3f83f3
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 21675041597
noncomputable def c638tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc10f043fc3ff3ffc03f0cfc00c00f00fc3cfc
noncomputable def c638tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83c23f0bfc20308cc2f008f02fc0bcc2
noncomputable def c638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c638tll c638tlr
noncomputable def c638trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fef0f833e3cf8cfe
noncomputable def c638trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcffff0fc33f0fcc03f30fcf3f
noncomputable def c638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c638trl c638trr
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c638t⟩
theorem c638tll_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tll.values = true := by
  decide +kernel
theorem c638tlr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tlr.values = true := by
  decide +kernel
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c638tll c638tlr (by decide +kernel) c638tll_closed c638tlr_closed
theorem c638trl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638trl.values = true := by
  decide +kernel
theorem c638trr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638trr.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c638trl c638trr (by decide +kernel) c638trl_closed c638trr_closed
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 21739041597
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00803e0f07ffc0304c020ff0cfcf3f03f000c00f003f0ffc
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fc03f30fc3fffff83fe3ff8cfef0f80fef3f83f3
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 23467041217
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc03e0cf83033c080c200c00c13008cc2
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 23787089217
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc33300fc03e3308fc20cf8f020f34c023fc00300cc0cf003040c2
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 23787169217
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc200f83fd300bc023fc00c100c0cf00fc03c1
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffffe0ccc03ff3f83fef0f80fe33f8ffe
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 24107041217
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308f02fc080c20f04c0200c00f00307c02
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f3cf80fe00f8c3e0cf8333
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 24171041217
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc03e0cf83333c080c200c00c13008cc2
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 24427041457
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203070c1330703c00c303000f0c01
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc300fc0c300fb03e300f0c3
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 24427041537
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfef0f80fe00f8c02f008c3e03040fc0ff03f000c00f000f03c1
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc3c300ffffe0ff8ffe030fc3f
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 24491169217
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfef0f80fe00f8c02f008c3e03f43c100f43f000c00f003043fd
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc3c300ffffe0ff8ffe030fc3f
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 24747041217
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc03e0cf80c33008f0200c03300304cc2
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 25067041537
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe30fbc3ef0083c1300803e3ff0cfc0ff0c3c00c03f003f00c1
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fc0f30fccffef3f83fefff8c3f
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 25131049217
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037cc130370c100c30300304cc1
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f300fb03e03cccf3
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 25387041217
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0ff80fe30fbc3e33f8c02f0080c100c03f00f0403e
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f3fff80f300fc0ff
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 25451041217
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83fef0f80fe33fbc0200f83c100c00c13008c3e
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f3fff80f300fc0ff
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 1067369297
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c300c00c3c3003c00c1
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f80fec3fbc323337ccd30c803e
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 427369397
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc3200f8003c0300c100c3c300030ccd
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 1195369397
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcfe30cc0fe30fbc3e33fbc32f334c320304030f0c300c333403e
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 491369597
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0430d0f073c13f0703c03040f000c3c30c3c30c1
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc330f80fec3f8c32f0c8ccd3c37f0df33403e
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 1131369597
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323f37fcdf3343c133343cdcff30fc0ff303c00c3c3003f00c1
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff3f3cfffe33cc3f30ff8cfef3fbc3e00f8c3e03f8ffe
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 1195369597
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd30c80c100c3c30c0f0ccd
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfffe33cc3fef0f8cfef3f8ffe
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 6187393217
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c3c00c100c3c3003c30c1
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03fb0fe00cc03ef334c32f0c8c3e
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 12715393217
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc33f0cccfef0f80fef3f803e30cbc323334030f0c00c1f334c3e
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 20523393217
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323f37fcdf3343c133343cdffc03f03fc0cf000c3c30f3c00c1
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ffffec0ff0ff0ff8cfef3fbc3e00f8c3e03f8ffe
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 25451393217
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfe30fbc3ef0cbfcd30c803e0f34ccdf3340c100c3c300f04fcd
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ffff3c0ff0ff0fcccf3f3ccffef3f83fefff8ff3
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 25515393217
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf8c32f0c8ccd00c3c300307ccd
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3ccffe33fbcfe0ffbffe
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 107409297
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3200f80030c300c100c3c300030ccd
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 171409297
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33334c3200f80c100c3c300c3000d
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 235409297
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3200f80c100c3c300c30ccd
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 427409297
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000c00c3000f830320c3c8033e03304030c003040330000c0f0303c03030cd
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 491409297
noncomputable def c668tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330000c330303c0c30330
noncomputable def c668tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330c30c33c30c0cc30030c0c033300c3c033030c
noncomputable def c668tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c668tlll c668tllr
noncomputable def c668tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330130c07c3010cc0403010c00730013c0070301
noncomputable def c668tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc1f33043cc1cf3070cc10030700c103304ccc1
noncomputable def c668tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62209) c668tlrl c668tlrr
noncomputable def c668tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c668tll c668tlr
noncomputable def c668trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccd33337cccd0f3340ccdf033430cdcc3370ccd
noncomputable def c668trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf2f03c830f2cc3cb00f2f00c83032003c8c0f2
noncomputable def c668trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c668trll c668trlr
noncomputable def c668trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33e00cfb033e30cfb3cf2333cbccf20f3c8003e
noncomputable def c668trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc30330f0cc33330cc0c3f000c00c3c030fc0c3
noncomputable def c668trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c668trrl c668trrr
noncomputable def c668tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c668trl c668trr
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c668t⟩
theorem c668tlll_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tlll.values = true := by
  decide +kernel
theorem c668tllr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tllr.values = true := by
  decide +kernel
theorem c668tll_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c668tlll c668tllr (by decide +kernel) c668tlll_closed c668tllr_closed
theorem c668tlrl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tlrl.values = true := by
  decide +kernel
theorem c668tlrr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tlrr.values = true := by
  decide +kernel
theorem c668tlr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62209) c668tlrl c668tlrr (by decide +kernel) c668tlrl_closed c668tlrr_closed
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c668tll c668tlr (by decide +kernel) c668tll_closed c668tlr_closed
theorem c668trll_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trll.values = true := by
  decide +kernel
theorem c668trlr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trlr.values = true := by
  decide +kernel
theorem c668trl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c668trll c668trlr (by decide +kernel) c668trll_closed c668trlr_closed
theorem c668trrl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trrl.values = true := by
  decide +kernel
theorem c668trrr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trrr.values = true := by
  decide +kernel
theorem c668trr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c668trrl c668trrr (by decide +kernel) c668trrl_closed c668trrr_closed
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c668trl c668trr (by decide +kernel) c668trl_closed c668trr_closed
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 2) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 619409297
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cd0c3343ccd03c30fff000c3000c13f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c0fc30030c030303c0c0cc30000c003e030f833320c0c83c320fcc80c03
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 747409297
noncomputable def c670tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c030030c0c03333303ccc3300cf0cc3033030cc0f030000c3303000cc03330
noncomputable def c670tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf304fcc1f33070cc1333043cc1c0304f30c00304330c30c33c30cccc300cc1
noncomputable def c670tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c670tll c670tlr
noncomputable def c670trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cb3cf20c3cb3ccd0c0cb30f2f33370ccd3333730cdf033430cd033343ccd
noncomputable def c670trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cfccf3033ccc0f3f03cf0cf3003ccc033f00ccc33e00cfb033ef0cfb00f3
noncomputable def c670tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c670trl c670trr
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c670t⟩
theorem c670tll_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tll.values = true := by
  decide +kernel
theorem c670tlr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tlr.values = true := by
  decide +kernel
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c670tll c670tlr (by decide +kernel) c670tll_closed c670tlr_closed
theorem c670trl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670trl.values = true := by
  decide +kernel
theorem c670trr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670trr.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c670trl c670trr (by decide +kernel) c670trl_closed c670trr_closed
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 811409297
noncomputable def c671tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330000c330303c0c30330
noncomputable def c671tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330300c0cc3033c00c00033000c30030f00c
noncomputable def c671tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c671tlll c671tllr
noncomputable def c671tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c10c007300100307c30c00c33030c30c30f30c
noncomputable def c671tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0373cc13f307ccc1033070cc1333043cc1
noncomputable def c671tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c671tlrl c671tlrr
noncomputable def c671tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248844) c671tll c671tlr
noncomputable def c671trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccdcc3340ccdc3337c0cd0cc37330d3033430cd
noncomputable def c671trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c830f2cc3c830320f3373ccd300cb3032
noncomputable def c671trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c671trll c671trlr
noncomputable def c671trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cfc33e000cf033e000f8c03e00cf8c33e
noncomputable def c671trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33cc0cf3c33cf00f300ccf0333003cfc0f3
noncomputable def c671trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c671trrl c671trrr
noncomputable def c671tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c671trl c671trr
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c671t⟩
theorem c671tlll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlll.values = true := by
  decide +kernel
theorem c671tllr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tllr.values = true := by
  decide +kernel
theorem c671tll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c671tlll c671tllr (by decide +kernel) c671tlll_closed c671tllr_closed
theorem c671tlrl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlrl.values = true := by
  decide +kernel
theorem c671tlrr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlrr.values = true := by
  decide +kernel
theorem c671tlr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c671tlrl c671tlrr (by decide +kernel) c671tlrl_closed c671tlrr_closed
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248844) c671tll c671tlr (by decide +kernel) c671tll_closed c671tlr_closed
theorem c671trll_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trll.values = true := by
  decide +kernel
theorem c671trlr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trlr.values = true := by
  decide +kernel
theorem c671trl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c671trll c671trlr (by decide +kernel) c671trll_closed c671trlr_closed
theorem c671trrl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trrl.values = true := by
  decide +kernel
theorem c671trrr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trrr.values = true := by
  decide +kernel
theorem c671trr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c671trrl c671trrr (by decide +kernel) c671trrl_closed c671trrr_closed
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c671trl c671trr (by decide +kernel) c671trl_closed c671trr_closed
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 875409297
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ccc3e03cfc32f334c3200fb0c1fc300c1cc30030f0c030c3c30ccd
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 1067409297
noncomputable def c673tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2006f5c8626e01bd7200063d74924626ef5d2492e9bbd74924000801c249189b8070924000000006008938000180ba4e0000602e9b8070924
noncomputable def c673tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13748deba5d0312b7ae975374800381d0000b7ad8c40c48deba5d0000000c8040000deb6110018f5bd72189bbd6f5c8ba6ef5bd720044800381d
noncomputable def c673tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3202838099400) c673tll c673tlr
noncomputable def c673trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x189bbd6f4aeba6ef5bd2b989b806f4aeba6e01bd2b80063d6f4ae626e000123ae9b800048e01120000e09374800038200080001238006006f4ae
noncomputable def c673trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xc92deb7d34de4b7adf4d37900037c3032437adf4d3790deb7d30312b7aeef9374adebbbe4dd2000eef80c48debbbe4dd237aeef804900037c3
noncomputable def c673tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52747582398) c673trl c673trr
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1336990939741) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1eb7806f5bd637ac0018000), (unpackWindows 8 3 5 0xba6ec4dc00626e9031202240020000), c673t⟩
theorem c673tll_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tll.values = true := by
  decide +kernel
theorem c673tlr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tlr.values = true := by
  decide +kernel
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3202838099400) c673tll c673tlr (by decide +kernel) c673tll_closed c673tlr_closed
theorem c673trl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trl.values = true := by
  decide +kernel
theorem c673trr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673trr.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52747582398) c673trl c673trr (by decide +kernel) c673trl_closed c673trr_closed
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1336990939741) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 1131409297
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c1cc30f0c00c3c300c33f0c
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc0fec3f80f3f0c803e3337ccd30c8c3e
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 1259409297
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330c803e03cc0c100c3c300c30ccd
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 427409397
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c03c30fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3e0300c33320fcc8003e0ff3430320c3343ccd0cf343c32
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 619409397
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3000c13cfc0fff000c30ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30300c3f32000f80c3e0c0c83c320f33433cd0ff343332
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 2) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 2) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 875409397
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc3f32000f830320cf343fcd0ccc800c100c300f0c3cfc000303c0c0f0f03ffc030cd
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 1131409397
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c03c30fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3e030cc33320fcc8003e0ff3430320c3343ccd0cf343c32
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 1259409397
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc10c334030c3cfc0fff003c30ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff3030f80c33003cc33320fcc830320cf343fcd0f0c8003e
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 107409497
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3c0f8c0330c8cc1333403e030433cccf3c3000c3030c0f30c1
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 171409497
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x26ec000183400000032010001d84c806ab4000020101360033b608fa800c5f4aaec0000806abb00789900000cec2642ab4007899023ce00006000000000180410e0000602c438000180f3ea00016300020078dbc
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x136000ed8df5580004037d560002cceabf00787ce011e0676b0800233b07ce5f9e000eb8804780003825a080000e0976200003827d563c4fd657620003c1d011e000f075f558f13f21000806761b4002000078e
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1546725112861) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xce8078676000300018000), (unpackWindows 13 3 5 0x557e013755dbcfa91f55f9e023df55d5685d88b4100020000), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1546725112861) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 235409497
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e330cccd30c803eccf00c100c3c300cf30c1
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 427409497
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc3200f80c100c3c300cf0ccd
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 491409497
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304030d00cf0f3f03ffc00f3c3c3c0f3303fcc00c30000c0f0303f0c0fcf0
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c3fc30c30c003e030f83cc30ccc830320f0c833cd0c3343ccd0ff343f32
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 555409497
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c80c13337ccd0cf0f3c00c3c30f0f3f3c
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc3f0f833ef3c803e30f8f3e
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 747409497
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf300fbccd30cbc330304f3cfcf3c3c00c3c300cf0ccd
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 811409497
noncomputable def c688tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc3cff0f03c3c3c0f3f03ccf0f3f3300c0f0f030000c330303ccc3303c
noncomputable def c688tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30dfcc34f00dfc307fcc1fc037f33cfc007333cf0cf0333c3ccf000c1
noncomputable def c688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c688tll c688tlr
noncomputable def c688trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ef00fb30f20c0cb3032cf3c8fccdff3343ccd0c33730cdcf337c032
noncomputable def c688trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf3fc3cc3cf3cf3cc30f3cc3ccf3333c0cff033fccccf0f3
noncomputable def c688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c688trl c688trr
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c688t⟩
theorem c688tll_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tll.values = true := by
  decide +kernel
theorem c688tlr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tlr.values = true := by
  decide +kernel
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c688tll c688tlr (by decide +kernel) c688tll_closed c688tlr_closed
theorem c688trl_closed : every (GhostNGram.checkLocal c688M c688S 2) c688trl.values = true := by
  decide +kernel
theorem c688trr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688trr.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 2) c688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c688trl c688trr (by decide +kernel) c688trl_closed c688trr_closed
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 2) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 875409497
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf300f8c32f0cbc3e3337f3c030433c00c3c303cf3ccd
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 1195409497
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320304ccdf334f3c00c3c300cf3f3c
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cfcfe00fbc3e33f83fe
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 107409597
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c3032000f800c1000c0f03000cf030cd
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 2) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 171409597
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c00304fff03f3c0f3f000cf0f3303fcc00c30000c0f0303f0c0f0f0
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f80cc30ccc83f32000f83fcd0c0c83ccd03c3430cd0cf343c32
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 619409597
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc10c334033c3cfc0fff003cf0ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0cc3030f800030300c33320fcc830320cf343fcd0f0c8003e
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 811409597
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300d03cf000c1030f0fff0000f0033c3f3c0ff303c3c0fc30000c0f0303ccc0f3f0
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc0cf3000f833320fcc80c3e0c0c833cd0ff3430cd0cc343f0d0f3343c32
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 1259409597
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc003e033cc03f30030430cd000c0f03000cf03032
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 2) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 1323417297
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c03070f01330040f0133c0430cc03004f030000c300300c3c30c01
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003e3003f03f2c0cc803f2000fb03cd0c0c830cd00c37030d00f340332
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xccc00), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 2) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 2) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 10283417297
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f00fc8003e0c0c830cd00f340332003040c0103c0430f0000c0f0300c330030d
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 16683417297
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f01003040f010f0073c010fc0430cccc33030f0000c0f030cc3c00c01
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3e300fc03f200cc8c33230fc8c3cd0c0cb30cd30c3430cd00f373032
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 2) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 20523417297
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f00fc8003e0c0c830cd00f340332003040c0103c0430f0000c0f0300c330030d
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 2) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 21803417297
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330c10030430c10fc073c0103c073f010300430cccc33030f0000c0f030cc3c03c01
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300f8c03f30fc8c33200fc8003ecc0c8c3cd0c0cb30cd30c3430cd00f340332
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 2) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 2) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
