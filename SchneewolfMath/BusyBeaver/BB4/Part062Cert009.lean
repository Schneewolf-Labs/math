import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c784M : Machine 4 := unpackMachine4 229877447
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d30f4031c0c403df3000fc0000c0033030fc
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc3c0c8c32ccf4f3dfcf703e
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 233077447
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3130f7cfc00c703103f30fc0000cc0f300cfc
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fc32c0fbc03fcf70320cf733d3cf4c32
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 236277447
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c703130f40fc0000cc0f3030fc
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330cc323cf7f3dc0cb03e
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 239477447
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d00c703130f40fc0000cc0f3030fc
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330cc323cf7f3dc0cb03e
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 1) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 245877447
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc330cbf3dc0cb03e0cf403130f7cc00000cc003f0f3d
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 255477447
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3f00ccc330cbf3dc0cb03e0cf403130f7cc00000cc003f0f3d
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 527477447
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0ec00cc3d00000fc00c4c32
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 565877447
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c8c3e00c400003f0c3d
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 22338677447
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc32f00cc3d00000fc00c40fd
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 1173877447
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc40fc33f3cfc0cf0f3c0000c3cf0f3f3c
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc0e333bccef0f4c3233c7cf130f7c32
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 22978677447
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc32f0ccc3d00000fc00c43fd
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 1295501447
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccef33b0fd30f40fd30c8ff10fc73f100c400003f30fcc0c7ff1
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 2575501447
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cccef33b0fd30f40fd30c8ff10fc73f100c400003f30fcc0c7ff1
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 8975501447
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd0fc4c3df0f403130c4cfc00000fc3ff0f31
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cf3338fcec03fc32f3cbffd0ff4ffd30cbff2
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 10255501447
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03f4c3233383f100000fc00c4c3d
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 15375501447
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd30f7c3d3fc43f1cfc7ff1c0c7cfc00c70fc00000fc33f0c31
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3f38ccef33bfce30c8ffdfff43fd33f7cfdcff7c32
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 16655501447
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef33b0fd30f40fd30c8ff10fc73f100c400003f30fcc0c7ff1
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 23055501447
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30f40fd33f403100000fc0ff03f1
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccce30c8cf23fc8fce
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 1327501447
noncomputable def c802tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff0cfcf3f00fc0003000c0f30fc
noncomputable def c802tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4ff1ffc43f1c0c4c31f0c73f1
noncomputable def c802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c802tll c802tlr
noncomputable def c802trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c802trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33cffef0c8cfef3fbffe
noncomputable def c802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c802trl c802trr
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c802t⟩
theorem c802tll_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tll.values = true := by
  decide +kernel
theorem c802tlr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tlr.values = true := by
  decide +kernel
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c802tll c802tlr (by decide +kernel) c802tll_closed c802tlr_closed
theorem c802trl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802trl.values = true := by
  decide +kernel
theorem c802trr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802trr.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c802trl c802trr (by decide +kernel) c802trl_closed c802trr_closed
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 2607501447
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccfef3fb0fd30f40fd30c8ff10fc73f100c400003f30fcc0c7ff1
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 3887501447
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3d003f403f10c0f4333d3ff0000fc00000f0c03cf000031
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3c30fe0f3f8f00ff33cbc3f2f00c83032f03cbcff2
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 2) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 2) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 7727501447
noncomputable def c805tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb5bca04000000228100000aaca0405b80076e42df2b7caf1337cadf2bc4be6e001db9337cd572bc4000b55caf10b7cd572bc42df2004af10000000010000000025a500028012bc4cdf2004af10002adf2bc4
noncomputable def c805tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbe6ef5bf326f9bad6fcc9016ef5bf326f9b82abcc9be6e000332405b82abcc9016eb5bf326f9b80155b5000000556d405b80155b5cdda0002a74000556b7950000b7ade54b768000a9d001a0002a9405b8000cc9
noncomputable def c805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64418433) c805tll c805tlr
noncomputable def c805trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa00562bb37c8000382000a000122af9badeb7e5be6f55adf9405badeb7e52df20000e0b37cbd6f5dd000af5bd774b7cbd6f5dd2df2b5bd774b7c82ab5ddcdf20aad774002ad6f5ddcdf2b5bd77405bd56b7e5
noncomputable def c805trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f988000957be62f5be4bc0588000957be62b5be4bef9882ab92f0162b5be4bc058bd6f92fcdf2b7ae2f8002adeb8be2df2b7ae2f8b7cd56b8becdf200562b8002d56b8becdf355ae2f805882ab92f
noncomputable def c805tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789334546606) c805trl c805trr
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 673887709) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x55eb7ad6f0556b7aeab58000), (unpackWindows 6 3 5 0x337c96f9be6e02dc0028000), c805t⟩
theorem c805tll_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tll.values = true := by
  decide +kernel
theorem c805tlr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tlr.values = true := by
  decide +kernel
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64418433) c805tll c805tlr (by decide +kernel) c805tll_closed c805tlr_closed
theorem c805trl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805trl.values = true := by
  decide +kernel
theorem c805trr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805trr.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789334546606) c805trl c805trr (by decide +kernel) c805trl_closed c805trr_closed
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 2) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 673887709) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 9007501447
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03f4c3233f83f100000fc00c4c3d
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 14127501447
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d00c7c310fc4cfcf3f3c3c0003c0003f3ffc
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33f8ffef0ffffd30c83fd33f7cfd3ff7c32
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 15407501447
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f7c3df3f003100000fc33f3c31
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcffef0ffcff30cbc320ff4ffdfff4cfe
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 16687501447
noncomputable def c809tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c720002a7671c8000a9d0001bbbca04000557779500017ddde54000000228100000aaca040588007ccc0000000040000000096948ce2001f3300002eef281
noncomputable def c809tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2719eefbbc5016355df736719aefbbc5000bbbeef14b19eefbbc59c660aaef14002aefbbc5000000556d400282abbc52c660aaef14b19aefbbc5
noncomputable def c809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1744833189) c809tll c809tlr
noncomputable def c809trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb55de2f8002df778be000a00562b8b1980158ae9c6600562b8b1980003829c660000e0805880155e501637ddf736338df77dcd8ce20055794002800048a
noncomputable def c809trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58eefb9df8ce3bbee77e33882ab9df0162bbee77e338aefb9df0162000275e33880009d79c6755de3b8b19df778ee9c677dde3b805882ab9df
noncomputable def c809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762848966894) c809trl c809trr
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420437908941) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bbed77ddf77aaee00541558000), (unpackWindows 6 3 5 0x271996338ce202c40028000), c809t⟩
theorem c809tll_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tll.values = true := by
  decide +kernel
theorem c809tlr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tlr.values = true := by
  decide +kernel
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1744833189) c809tll c809tlr (by decide +kernel) c809tll_closed c809tlr_closed
theorem c809trl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809trl.values = true := by
  decide +kernel
theorem c809trr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809trr.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762848966894) c809trl c809trr (by decide +kernel) c809trl_closed c809trr_closed
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420437908941) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 20527501447
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fd3ff003100000fc33f03f1
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3ffbc3ff3fcc320ff4ffdfff4cfe
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 21807501447
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33f8ffd30c8ffe33f4c3d03f403100000fc0fc43fd
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 23087501447
noncomputable def c812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03f4c3233f83f100000fc00c4c3d
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c812t⟩
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  decide +kernel
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 14095509447
noncomputable def c813tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c030f03c3c00cf0003c0000003000cc00303c0
noncomputable def c813tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f000fcc03f03f3cfcf00303ccc0f33f3c
noncomputable def c813tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62400) c813tllll c813tlllr
noncomputable def c813tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcc0ff0c3fcf0ff33cfc3c3f3f0fc0f3f003fc
noncomputable def c813tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff3cffc0fff30ffc3cff3f3fc03ff0cffc
noncomputable def c813tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c813tllrl c813tllrr
noncomputable def c813tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c813tlll c813tllr
noncomputable def c813tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f31c3cc4cf31f3cc4f031ffff00031c00c40f31
noncomputable def c813tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f4c03df00f4003d3fcc7ff313cfc7003d
noncomputable def c813tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c813tlrll c813tlrlr
noncomputable def c813tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf43f3dcfcf4cf3dfc0f40f3dc3cf7cf3d
noncomputable def c813tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3f73cfd3f3f7f0fd0c3f730fd3c3f43cfd
noncomputable def c813tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261949) c813tlrrl c813tlrrr
noncomputable def c813tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c813tlrl c813tlrr
noncomputable def c813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c813tll c813tlr
noncomputable def c813trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f2003cb00f2303c83032ccff4f3fdfcff7f032
noncomputable def c813trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c8ccf2f33c80cf2cc3c8f0f2fc3cb0cf2
noncomputable def c813trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c813trlll c813trllr
noncomputable def c813trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cefcfc800cec033b33f23f3cbfcf20cfc8f3f2
noncomputable def c813trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf33bccce0f33b0cce3c33bf0ce03338ccce
noncomputable def c813trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c813trlrl c813trlrr
noncomputable def c813trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c813trll c813trlr
noncomputable def c813trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ce0cf3b33ce3cf38c3ceff33803cec0f3bc3ce
noncomputable def c813trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffcefff383fcec3f38cfcef3f3b3fce
noncomputable def c813trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c813trrll c813trrlr
noncomputable def c813trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc00ffc03fccf3ff00fc0f3fc3cffcf3f
noncomputable def c813trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fff03ff30fffccff033ff0cff333fc03ff
noncomputable def c813trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c813trrrl c813trrrr
noncomputable def c813trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c813trrl c813trrr
noncomputable def c813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c813trl c813trr
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c813t⟩
theorem c813tllll_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tllll.values = true := by
  decide +kernel
theorem c813tlllr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlllr.values = true := by
  decide +kernel
theorem c813tlll_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62400) c813tllll c813tlllr (by decide +kernel) c813tllll_closed c813tlllr_closed
theorem c813tllrl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tllrl.values = true := by
  decide +kernel
theorem c813tllrr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tllrr.values = true := by
  decide +kernel
theorem c813tllr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c813tllrl c813tllrr (by decide +kernel) c813tllrl_closed c813tllrr_closed
theorem c813tll_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c813tlll c813tllr (by decide +kernel) c813tlll_closed c813tllr_closed
theorem c813tlrll_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlrll.values = true := by
  decide +kernel
theorem c813tlrlr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlrlr.values = true := by
  decide +kernel
theorem c813tlrl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c813tlrll c813tlrlr (by decide +kernel) c813tlrll_closed c813tlrlr_closed
theorem c813tlrrl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlrrl.values = true := by
  decide +kernel
theorem c813tlrrr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlrrr.values = true := by
  decide +kernel
theorem c813tlrr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261949) c813tlrrl c813tlrrr (by decide +kernel) c813tlrrl_closed c813tlrrr_closed
theorem c813tlr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c813tlrl c813tlrr (by decide +kernel) c813tlrl_closed c813tlrr_closed
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c813tll c813tlr (by decide +kernel) c813tll_closed c813tlr_closed
theorem c813trlll_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trlll.values = true := by
  decide +kernel
theorem c813trllr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trllr.values = true := by
  decide +kernel
theorem c813trll_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c813trlll c813trllr (by decide +kernel) c813trlll_closed c813trllr_closed
theorem c813trlrl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trlrl.values = true := by
  decide +kernel
theorem c813trlrr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trlrr.values = true := by
  decide +kernel
theorem c813trlr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c813trlrl c813trlrr (by decide +kernel) c813trlrl_closed c813trlrr_closed
theorem c813trl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c813trll c813trlr (by decide +kernel) c813trll_closed c813trlr_closed
theorem c813trrll_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trrll.values = true := by
  decide +kernel
theorem c813trrlr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trrlr.values = true := by
  decide +kernel
theorem c813trrl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c813trrll c813trrlr (by decide +kernel) c813trrll_closed c813trrlr_closed
theorem c813trrrl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trrrl.values = true := by
  decide +kernel
theorem c813trrrr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trrrr.values = true := by
  decide +kernel
theorem c813trrr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c813trrrl c813trrrr (by decide +kernel) c813trrrl_closed c813trrrr_closed
theorem c813trr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c813trrl c813trrr (by decide +kernel) c813trrl_closed c813trrr_closed
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c813trl c813trr (by decide +kernel) c813trl_closed c813trr_closed
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 14127509447
noncomputable def c814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3203f80310003c0003f0c3d
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  decide +kernel
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 127509447
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330c80fe00c400003f0c3d
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 5314717447
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf33c803230c800330f40310cc40fc00000c00ff0cfd
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 16677917447
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230f80310003c0003f0c3d
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 19010717447
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc33f3f4c3230f400003f003133f4c3f
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 21781917447
noncomputable def c819tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xb95a9d9277e56a7647e78dc7d7277c04a76400b0149d90b9cd71f5c7e735c7d70000f70b140000000800000024b140008dc2c50b9e371f5c
noncomputable def c819tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x2e78e55da5f9e3957692e70008544b9cd957697e73655da677c000d1d00b0003c94000f445017e70077e100000085010008d11405f9c002149
noncomputable def c819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 49862008708) c819tll c819tlr
noncomputable def c819trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x2d900050f801403dc469e10001c0801400090a7d900048da77cd9639d00b8e58e7677e58d97100b00f65c402e58d97100b3658e7677e39639d
noncomputable def c819trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x2e796395fdf9e58e57f00096344bcb9c03657f7e700d95fe75c035c969d79637258b66395a8e2d93656a39f64d95a8e7d98e56a3800003d12f
noncomputable def c819tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 374922310) c819trl c819trr
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 169584318833) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x8e536596300f00d000), (unpackWindows 5 2 6 0x7e72e79df00b000), c819t⟩
theorem c819tll_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tll.values = true := by
  decide +kernel
theorem c819tlr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tlr.values = true := by
  decide +kernel
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 49862008708) c819tll c819tlr (by decide +kernel) c819tll_closed c819tlr_closed
theorem c819trl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819trl.values = true := by
  decide +kernel
theorem c819trr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819trr.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 374922310) c819trl c819trr (by decide +kernel) c819trl_closed c819trr_closed
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 169584318833) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 21804317447
noncomputable def c820tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a0002694002826bbed00019bbca04bba800099d8eea00026740000002281000009aca0405d8007ac4000000004000000009694dc76001eb100002eef281
noncomputable def c820tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800048a000a004f6ba3b8e6f9bed2ee20000e0a3b880003828ee2bbe6fb4002e6f9bed8ee209aefb4002aef9bed2ee2bbe6fb4bb8e6f9bed
noncomputable def c820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805443124205) c820tll c820tlr
noncomputable def c820trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdc779be6378bb8cd77de60176bbe637b71daef98de01779be637b71d80008ce017609ae378002df37dbe8ee2004f6b8002cd77dbe0176000233b71d826b8de
noncomputable def c820trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5d80135d7dc76004d75f71dcd77cc701777cdf31f71ddf37cc700017cdde5c00000135b72ee37cdf79a3b8df37de6000135dde5c05dcd77cc7
noncomputable def c820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454789258726) c820trl c820trr
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805440667054) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be577cdf379aee004c1358000), (unpackWindows 6 3 5 0x371d80bb8ee25dc40028000), c820t⟩
theorem c820tll_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tll.values = true := by
  decide +kernel
theorem c820tlr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tlr.values = true := by
  decide +kernel
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805443124205) c820tll c820tlr (by decide +kernel) c820tll_closed c820tlr_closed
theorem c820trl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trl.values = true := by
  decide +kernel
theorem c820trr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trr.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454789258726) c820trl c820trr (by decide +kernel) c820trl_closed c820trr_closed
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805440667054) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 21807517447
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0fccfe3ff80ff3ff4c3d33f403100000fc0fc4c32
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 24386717447
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c300c400003f0c3d
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 25026717447
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fcfffd30c80fff0f403130f4cfc00000fc3ff3cfd
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 140197467
noncomputable def c824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030f03230c8c0e00c400d0000cc003f030d
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  decide +kernel
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 588197467
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33320c3703230c80fc0000cc03f00031
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c303030cf0ec3cb3f23038003
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 780197467
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313037cfc00c703103f30fc0000cc0f300cfc
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3ccc0ef03b033c0c8c32cc34f0dfc37c32
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 1) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 1228197467
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc3230380f300c430d0000cc003f3032
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 76237467
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0e3c3b0f2ccc8f32cfcb03200c430d3f000000c00cc003f0c32
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 140237467
noncomputable def c829tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc7f33100cc7f3fc000c433310cff000fc00ff3c0c000000c0c00c300f3fc
noncomputable def c829tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0ce0300c30cef0038300e3c338f0f2fc3c83032c00c8c0320c3c8c00e
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c829t⟩
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tl.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tr.values = true := by
  decide +kernel
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 2) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 204237467
noncomputable def c830tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x93e4001e9200f90007a487be4001e9200001e91c2000000000400000000b794000148ade500078007a48
noncomputable def c830tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c9e03adf71ef780eb7dc93de03adf7000780eb7dc03e403ae921ef900eba4893e403ae9200f780eb7dc
noncomputable def c830tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2141309663816) c830tlll c830tllr
noncomputable def c830tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8a064f79d6b7dc7c9e75adf700f79d6b7dc7be403adf724f900eb7dc001e75adf71ef79d6b7dc
noncomputable def c830tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7be403d2f25f2780f4bc903e403d2f25ef780f4bc9000003d18f400780f4bc903de03d2f264f780f4bc9
noncomputable def c830tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86213249) c830tlrl c830tlrr
noncomputable def c830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66841393116) c830tll c830tlr
noncomputable def c830trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x94a40000e080f900003827ca40000e0a4f79d74bc9001e75d2f240f79d74bc97bde75d2f25f279d74bc9
noncomputable def c830trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c9e001e4b9ef7800792e93de001e4b8007800092e7be4000247a4f9000091e7ca400024780f7800792e
noncomputable def c830trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c830trll c830trlr
noncomputable def c830trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7a3100e4fb80eb5d2000a7a457880fb80eb5d293ee001d749f2b80075d27bee03ad7480fb80075d203e403d2519f2900075d2001e7a464b80f780eb92e7bde03ae4ba4f780eb92e001003d22c9efb80075d2
noncomputable def c830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128424761646) c830trl c830trr
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540742593481) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf43d2203ac0038000), (unpackWindows 10 3 5 0x1f2949f27be407c9f27c9ef7bde07bc0078000), c830t⟩
theorem c830tlll_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tlll.values = true := by
  decide +kernel
theorem c830tllr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tllr.values = true := by
  decide +kernel
theorem c830tll_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2141309663816) c830tlll c830tllr (by decide +kernel) c830tlll_closed c830tllr_closed
theorem c830tlrl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tlrl.values = true := by
  decide +kernel
theorem c830tlrr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tlrr.values = true := by
  decide +kernel
theorem c830tlr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86213249) c830tlrl c830tlrr (by decide +kernel) c830tlrl_closed c830tlrr_closed
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66841393116) c830tll c830tlr (by decide +kernel) c830tll_closed c830tlr_closed
theorem c830trll_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trll.values = true := by
  decide +kernel
theorem c830trlr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trlr.values = true := by
  decide +kernel
theorem c830trl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c830trll c830trlr (by decide +kernel) c830trll_closed c830trlr_closed
theorem c830trr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trr.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128424761646) c830trl c830trr (by decide +kernel) c830trl_closed c830trr_closed
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 2) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540742593481) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 396237467
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33038f0ec3cb3323ccb3f2c0c80310c34fc00000cc003f0c32
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 460237467
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33038f0ec3cb3323ccb3f2c0c80310c34fc00000cc003f0c32
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 524237467
noncomputable def c833tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3e47a46921ef91e91a487be403ae921f290007a4803e403ae9224f900eba487be4001e9200078007a4803e4001e920000000b794000000004000003107100000083ade524f90007a48
noncomputable def c833tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x79d6b7dc03de75adf71ef900eb7dc7c9e03adf700f900eb7dc93e403adf700f780eb7dc7bde03adf724f95199a4803e54666921ef95199a48001e03adf724f780eb7dc
noncomputable def c833tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540773644872) c833tlll c833tllr
noncomputable def c833tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f27b32b7dc00000008a05ef7b32b7dc001eccadf700f7b32b7dc93deccadf71ef7d22b7dc93df48adf70007d22b7dc93de75adf71f279d6b7dc03df48adf71f27d22b7dc
noncomputable def c833tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef79d74bc993de75d2f240079d74bc97be403d2f264f900f4bc903de75d2f264f780f4bc97c9e03d2f240f780f4bc9000003d18f400780f4bc97bde03d2f240f900f4bc9
noncomputable def c833tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34480769) c833tlrl c833tlrr
noncomputable def c833tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128052926428) c833tll c833tlr
noncomputable def c833trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f29000038294a40000e09f27b334bc97bdeccd2f264f7b334bc903e40000e09f27d234bc9001eccd2f25ef7d234bc9001f48d2f240f7d234bc993df48d2f240f7b334bc9
noncomputable def c833trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f27800792e7be4001e4b9ef7800792e001e00024b80f7800792e93de001e4b9f29000091e03e54622479ef9000091e000a0001628002b10758a93e40002479f291e8cca2
noncomputable def c833trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85492610) c833trll c833trlr
noncomputable def c833trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f2900075d203ee001d749f2900f48b27bdf46664ba4f7d19992e7be403d2519ef79e9192e93de7a464ba4f780eb92e03de03ae4b9ef780eb92e03de7a464b80f7d19992e
noncomputable def c833trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef91e8c96600007a3100defbd1995d293ee7a457480fbd1995d293ef466574a4fb80eb5d203ee7a457480fb80eb5d293ee001d749f2b80075d27bee03ad749efb9e915d2
noncomputable def c833trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2129095849426) c833trrl c833trrr
noncomputable def c833tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2064677166) c833trl c833trr
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2140937866185) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x519901e87a44f4600eba310c41c0038000), (unpackWindows 10 3 5 0x1f2949f27be407c9f27c9ef7bde07bc0078000), c833t⟩
theorem c833tlll_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tlll.values = true := by
  decide +kernel
theorem c833tllr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tllr.values = true := by
  decide +kernel
theorem c833tll_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540773644872) c833tlll c833tllr (by decide +kernel) c833tlll_closed c833tllr_closed
theorem c833tlrl_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tlrl.values = true := by
  decide +kernel
theorem c833tlrr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tlrr.values = true := by
  decide +kernel
theorem c833tlr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34480769) c833tlrl c833tlrr (by decide +kernel) c833tlrl_closed c833tlrr_closed
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128052926428) c833tll c833tlr (by decide +kernel) c833tll_closed c833tlr_closed
theorem c833trll_closed : every (GhostNGram.checkLocal c833M c833S 2) c833trll.values = true := by
  decide +kernel
theorem c833trlr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833trlr.values = true := by
  decide +kernel
theorem c833trl_closed : every (GhostNGram.checkLocal c833M c833S 2) c833trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85492610) c833trll c833trlr (by decide +kernel) c833trll_closed c833trlr_closed
theorem c833trrl_closed : every (GhostNGram.checkLocal c833M c833S 2) c833trrl.values = true := by
  decide +kernel
theorem c833trrr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833trrr.values = true := by
  decide +kernel
theorem c833trr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2129095849426) c833trrl c833trrr (by decide +kernel) c833trrl_closed c833trrr_closed
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 2) c833tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2064677166) c833trl c833trr (by decide +kernel) c833trl_closed c833trr_closed
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 2) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2140937866185) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 588237467
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33038f0ec3cb3323ccb3f2c0c80310c34fc00000cc003f0c32
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 716237467
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03f00310034cc00000c003c00fc0
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0e3c3b0f230cb3323ccb3f2
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 780237467
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331fccc7f3fc000c43331003f033fc00003c0c00c300f3fc
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc300e3c33bf0ce3c3cbf0f2c00c8c0320c0cbc00e
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 2) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 2) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 844237467
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333038f0ec3cb3323ccb3f2c0c80310c34fc00000cc003f0c32
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 1036237467
noncomputable def c838tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf900eba487be403ae921ef90007a4893e4001e921f290007a480000c4ade500078007a480000000040000051891000000002de500f90007a48
noncomputable def c838tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3de75adf71ef900eb7dc93e403adf700079d6b7dc93de03adf71f2780eb7dc001e03adf700f780eb7dc7bde03adf700f900eb7dc
noncomputable def c838tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540742556232) c838tlll c838tllr
noncomputable def c838tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24f91e91a6000000008a05f27d22b7dc03e47a46981ef91e91a6003df48adf71ef7d22b7dc93de75adf71f279d6b7dc001f48adf724f7d22b7dc
noncomputable def c838tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e75d2f240f900f4bc97be403d2f264f900f4bc97bde03d2f264f780f4bc9000003d18f400780f4bc903de03d2f25f2780f4bc9
noncomputable def c838tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51520129) c838tlrl c838tlrr
noncomputable def c838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128052926428) c838tll c838tlr
noncomputable def c838trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f29000038294a40000e0a4f7d234bc97c9f48d2f240f90000382001f48d2f240f7d234bc97bde75d2f264f79d74bc97c9e75d2f25ef7d234bc9
noncomputable def c838trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7c9e001e4b80f7800792e7bde001e4ba4f7800792e7ca400024780f91e8cc26000b4625629ef9000091e93e40002478007800092e
noncomputable def c838trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c838trll c838trlr
noncomputable def c838trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ca4001d74a4f79e9192e7cb003d22c9ef900f494693de03ae4b80f79e9192e001f46264b80f780eb92e7bde03ae4b9ef79e9192e
noncomputable def c838trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7a3120c0fb9e915d27bee7a4574a4fb9e915d203ee03ad749efb80eb5d27bee001d74a4fb80075d27cae001d74a4fb80eb5d2
noncomputable def c838trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67511547346) c838trrl c838trrr
noncomputable def c838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128424761646) c838trl c838trr
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66468662217) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3d0f489e8c01d746240038000), (unpackWindows 10 3 5 0x1f2949f27be407c9f27c9ef7bde07bc0078000), c838t⟩
theorem c838tlll_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tlll.values = true := by
  decide +kernel
theorem c838tllr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tllr.values = true := by
  decide +kernel
theorem c838tll_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540742556232) c838tlll c838tllr (by decide +kernel) c838tlll_closed c838tllr_closed
theorem c838tlrl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tlrl.values = true := by
  decide +kernel
theorem c838tlrr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tlrr.values = true := by
  decide +kernel
theorem c838tlr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51520129) c838tlrl c838tlrr (by decide +kernel) c838tlrl_closed c838tlrr_closed
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128052926428) c838tll c838tlr (by decide +kernel) c838tll_closed c838tlr_closed
theorem c838trll_closed : every (GhostNGram.checkLocal c838M c838S 2) c838trll.values = true := by
  decide +kernel
theorem c838trlr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838trlr.values = true := by
  decide +kernel
theorem c838trl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c838trll c838trlr (by decide +kernel) c838trll_closed c838trlr_closed
theorem c838trrl_closed : every (GhostNGram.checkLocal c838M c838S 2) c838trrl.values = true := by
  decide +kernel
theorem c838trrr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838trrr.values = true := by
  decide +kernel
theorem c838trr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67511547346) c838trrl c838trrr (by decide +kernel) c838trrl_closed c838trrr_closed
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 2) c838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128424761646) c838trl c838trr (by decide +kernel) c838trl_closed c838trr_closed
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 2) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66468662217) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 1100237467
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0e3c3b0f2ccc8f32cfcb03203c430d03f00003300fc000c4c32
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 1164237467
noncomputable def c840tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e403ae921ef90007a4893e4001e921f290007a48000093ade500078007a480000000040000031271000000002de500f90007a48
noncomputable def c840tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24f900eb7dc7c9e03adf700f900eb7dc7be403adf71ef780eb7dc93e403ae92000780eb7dc03de03adf724f780eb7dc
noncomputable def c840tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128425695816) c840tlll c840tllr
noncomputable def c840tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9388a064f9522b7dc7ca47a4698000000022817c9e75adf700f9522b7dc03de75adf71ef79d6b7dc93de75adf71ef9522b7dc
noncomputable def c840tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x79d74bc903e403d2f25ef900f4bc993e403d2f264f780f4bc9001e03d2f240f780f4bc97bde03d2f25f2780f4bc9
noncomputable def c840tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1001021) c840tlrl c840tlrr
noncomputable def c840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2044114908) c840tll c840tlr
noncomputable def c840trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x14624e080f900003827ca40000e0a529000038203e548d2f25ef95234bc97bde75d2f264f79d74bc97c9e75d2f264f95234bc9
noncomputable def c840trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef7800792e7ca47a33098007800092e03de001e4b9f29000091e000ac49d629ef9000091e93e400024780f9518991e
noncomputable def c840trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c840trll c840trlr
noncomputable def c840trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24f900f494693de03ae4b9f279e9192e94b003d22c80f780eb92e7c9e001e4b9ef9000792e001ec49e4b9ef780eb92e
noncomputable def c840trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1e8c4837bee03ad74a4fb80eb5d27cae7a45749f2b80075d203ee001d749efb80075d293ee001d7480fb80eb5d2
noncomputable def c840trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2141309662674) c840trrl c840trrr
noncomputable def c840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540338968878) c840trl c840trr
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66468662217) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1e87a44f4600eba312c49c0038000), (unpackWindows 10 3 5 0x1f2949f27be407c9f27c9ef7bde07bc0078000), c840t⟩
theorem c840tlll_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tlll.values = true := by
  decide +kernel
theorem c840tllr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tllr.values = true := by
  decide +kernel
theorem c840tll_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128425695816) c840tlll c840tllr (by decide +kernel) c840tlll_closed c840tllr_closed
theorem c840tlrl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tlrl.values = true := by
  decide +kernel
theorem c840tlrr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tlrr.values = true := by
  decide +kernel
theorem c840tlr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1001021) c840tlrl c840tlrr (by decide +kernel) c840tlrl_closed c840tlrr_closed
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2044114908) c840tll c840tlr (by decide +kernel) c840tll_closed c840tlr_closed
theorem c840trll_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trll.values = true := by
  decide +kernel
theorem c840trlr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trlr.values = true := by
  decide +kernel
theorem c840trl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c840trll c840trlr (by decide +kernel) c840trll_closed c840trlr_closed
theorem c840trrl_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trrl.values = true := by
  decide +kernel
theorem c840trrr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trrr.values = true := by
  decide +kernel
theorem c840trr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2141309662674) c840trrl c840trrr (by decide +kernel) c840trrl_closed c840trrr_closed
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 2) c840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540338968878) c840trl c840trr (by decide +kernel) c840trl_closed c840trr_closed
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 2) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66468662217) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 1228237467
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c830dc0c80fc0000cc03f00031
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303ccc0e3ccb0f2cfc8f0e
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 140277467
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc330cb33dc0c8c0ec0f4031c0c40fc0000cc0c3f033d
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 780277467
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4031f0c7c3d03f0cfc0000cc0f303cfc
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f03bc3333cfc32fcf703230c8c0e
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 76317467
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc7f331000c4f3fcfcff0333100ff0033c003f3c0c000000c0c00c30033fc
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0ce0330c30cef0038300e3c338f0f2fc3c83032c00c8c0320c3c8c00e
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 2) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 2) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 140317467
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0e3c3b0f2ccc8f32cfcb03200f433d03f00003300fc000c4c32
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 204317467
noncomputable def c846tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c0f0f0330c000f0303c030303c0c00000000c0c030030c0
noncomputable def c846tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff333fc3cff3f3fc30ff3c3fcc03f003fcc0ff033fc
noncomputable def c846tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c846tlll c846tllr
noncomputable def c846tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033130cc40031c00c40331cfff0fffc33ff3cffc0fff3fffc
noncomputable def c846tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcc4cf31f3cc43f31fccc40f310ccc733313ccc70f31
noncomputable def c846tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c846tlrl c846tlrr
noncomputable def c846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200700) c846tll c846tlr
noncomputable def c846trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2c03cb0032300c8303230cf7c33dffcc4033dc0cf40032
noncomputable def c846trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003bf3f2c0038c00e0cfcb33f2cc3c8f0f2fc3c8f3f2
noncomputable def c846trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c846trll c846trlr
noncomputable def c846trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ce0cf3830cecc338f0cef0c38c0ce00c3b030e30c3bc0ce
noncomputable def c846trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff30c3cc3cf30cfcc3c330cccc33cf3bf3ce0330fccc3
noncomputable def c846trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c846trrl c846trrr
noncomputable def c846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c846trl c846trr
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c846t⟩
theorem c846tlll_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tlll.values = true := by
  decide +kernel
theorem c846tllr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tllr.values = true := by
  decide +kernel
theorem c846tll_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c846tlll c846tllr (by decide +kernel) c846tlll_closed c846tllr_closed
theorem c846tlrl_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tlrl.values = true := by
  decide +kernel
theorem c846tlrr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tlrr.values = true := by
  decide +kernel
theorem c846tlr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c846tlrl c846tlrr (by decide +kernel) c846tlrl_closed c846tlrr_closed
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200700) c846tll c846tlr (by decide +kernel) c846tll_closed c846tlr_closed
theorem c846trll_closed : every (GhostNGram.checkLocal c846M c846S 2) c846trll.values = true := by
  decide +kernel
theorem c846trlr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846trlr.values = true := by
  decide +kernel
theorem c846trl_closed : every (GhostNGram.checkLocal c846M c846S 2) c846trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c846trll c846trlr (by decide +kernel) c846trll_closed c846trlr_closed
theorem c846trrl_closed : every (GhostNGram.checkLocal c846M c846S 2) c846trrl.values = true := by
  decide +kernel
theorem c846trrr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846trrr.values = true := by
  decide +kernel
theorem c846trr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c846trrl c846trrr (by decide +kernel) c846trrl_closed c846trrr_closed
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c846trl c846trr (by decide +kernel) c846trl_closed c846trr_closed
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 2) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 396317467
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0e3c3b0f2ccc8f32cfcb03200c433d3f000000c00cc003f0c32
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 460317467
noncomputable def c848tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3e4001e9224f900eba40001e001e9200f900eba4000000000400000000b794000146e5e51ef900eba40
noncomputable def c848tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3e403adf724f780eb7dc7c9e03adf700f780eb7dc93e4001e921f290007a48001e03adf71ef780eb7dc
noncomputable def c848tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128424761928) c848tlll c848tllr
noncomputable def c848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7be403d2f25f2780f4bc903e403d2f25ef780f4bc9001e03d2f240f780f4bc993de03d2f2400051a82817c9e75adf7000000022817bde75adf724f900eb7dc001e75adf700f79d6b7dc93de75adf7000000f46bd
noncomputable def c848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128425695196) c848tll c848tlr
noncomputable def c848trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bde001e4b8007800092e03de001e4b9f29000091e7be4000247a4f9000091e000a7a3728a529000038203e40000e09f29000038293de75d2f240079d74bc903de75d2f25ef79d74bc97c9e75d2f24002800058a
noncomputable def c848trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7a3500e4fb80eb5d2001e7a365980fb80eb5d293ee001d749f2b80075d27bee03ad7480fb80075d203e403d20d9f2800075d27bde03ae4b9f27800792e7be4001e4b80f780eb92e93de03ae4b9efb80075d2
noncomputable def c848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540338968878) c848trl c848trr
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540742593481) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf43d1a03ac0038000), (unpackWindows 10 3 5 0x1f2949f27be407c9f27c9ef7bde07bc0078000), c848t⟩
theorem c848tlll_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tlll.values = true := by
  decide +kernel
theorem c848tllr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tllr.values = true := by
  decide +kernel
theorem c848tll_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128424761928) c848tlll c848tllr (by decide +kernel) c848tlll_closed c848tllr_closed
theorem c848tlr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tlr.values = true := by
  decide +kernel
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128425695196) c848tll c848tlr (by decide +kernel) c848tll_closed c848tlr_closed
theorem c848trl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848trl.values = true := by
  decide +kernel
theorem c848trr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848trr.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540338968878) c848trl c848trr (by decide +kernel) c848trl_closed c848trr_closed
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540742593481) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
