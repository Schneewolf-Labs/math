import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c604M : Machine 4 := unpackMachine4 25474637427
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0d0cc4c0dfff03fc3ff003133f3c3c03f03c00003c0030f3cfc
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff30fc3f300fcff233c83f203cfc3f
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 201077427
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f70fc00c7031f300c3c0003c0033000fc
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30f00ef00ccc3fcf70320cf733d3cf4c32
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 207477427
noncomputable def c606tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf300c3cf0f30c00003c000300cc0
noncomputable def c606tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331fff0031c0c73fc33f3cfc0ff0ffc
noncomputable def c606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c606tll c606tlr
noncomputable def c606trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32ccf4f3dfcf7c3d3cc7f3130f433d
noncomputable def c606trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330f00e30c8cf2f3c8003
noncomputable def c606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c606trl c606trr
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c606t⟩
theorem c606tll_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tll.values = true := by
  decide +kernel
theorem c606tlr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tlr.values = true := by
  decide +kernel
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c606tll c606tlr (by decide +kernel) c606tll_closed c606tlr_closed
theorem c606trl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606trl.values = true := by
  decide +kernel
theorem c606trr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606trr.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c606trl c606trr (by decide +kernel) c606trl_closed c606trr_closed
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 233077427
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303130c7cfcc3f0cfc00c4c3cf0f0cc00003c00f3000fc
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f0cb03ef00ff3dc0cb33df0f433d3cf4c32
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 239477427
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f70fc00c7031f300c3c0003c0033000fc
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc3c0c8c32ccf4f3dfcf703e
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 22338677427
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fd30cbc0303f00310003c0030f0c3d
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 22978677427
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc3fd30cbc3303f00310003c0030f0c3d
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 1295501427
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc733f1f00c40031300c403f1303f3303c003f0f0000000300000c0f3c0fc
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003cf0cecc0c830cefc338c0fdf03f7303dfcfc4303d003f43032
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 2575501427
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc4f3f1f0fc703f130fc433f1c00c700fc000c4303c00000f000003f003f1
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003cf0ce0c33b30cefc338c0fdf03f400fd0c0f7303dc03f43032
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 8975501427
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f7f310fc7c3100c4c313cc4ffc33f3cfcf0f0000f000c3c03f3ffc
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc03f0cf333bcf2ffc8fce30c8ffdfff7cfd03f4cfd0ff7c32
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 10255501427
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec03cc3d03f4c3203f00310003c0030f03f1
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 15375501427
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f30fc33f3c3c0003c0030f00fc
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7ff130f73f1c0c4c310fc4ff1
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c615tll c615tlr
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfce333bcceff38c323ff7ffd0ff70fd33f7cfdcff7c32
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 16655501427
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc4f3f1000c403f10cfc400fc303f0303c00000f000cc0f3c0fc
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03f0c338f0cefc33bc0fd0c0c800fd0c0f7303d303f73032
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 23055501427
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd30f7c3d00c4ffcfff03f1f3f00fc33f0c3c0003c00f0f03fc
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3f3bff2333b03ff3c8c3233c8ffdf3f43fdfff4ff2
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 10271501427
noncomputable def c618tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f00c00003c00fc03cc0
noncomputable def c618tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ffc00c43fc03f0cfcf3f0ffc
noncomputable def c618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c618tll c618tlr
noncomputable def c618trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff7f3d30f7c3d3cf40fd
noncomputable def c618trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce3f38cf200c8c323cc8ff2
noncomputable def c618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c618trl c618trr
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c618t⟩
theorem c618tll_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tll.values = true := by
  decide +kernel
theorem c618tlr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tlr.values = true := by
  decide +kernel
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c618tll c618tlr (by decide +kernel) c618tll_closed c618tlr_closed
theorem c618trl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618trl.values = true := by
  decide +kernel
theorem c618trr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618trr.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c618trl c618trr (by decide +kernel) c618trl_closed c618trr_closed
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 23071501427
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f3cc00003c00fc003c0
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ffc00c43fc03f0cfcf3f0ffc
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff7f3d30f7c3d3cf40fd
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce3f38cf230c8f3203c8ff2
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
