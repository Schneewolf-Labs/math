import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1599M : Machine 4 := unpackMachine4 617089397
noncomputable def c1599tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd0c3f43cfd003043c010fc040fc103f303ff000f303cf0000c030f003fc03001
noncomputable def c1599tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c0f0303ff80c3e00ff8000333fc8cf3230fc8c03203ff43ffd330c8003e
noncomputable def c1599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1599tl c1599tr
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1599t⟩
theorem c1599tl_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tl.values = true := by
  decide +kernel
theorem c1599tr_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599tr.values = true := by
  decide +kernel
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 2) c1599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1599tl c1599tr (by decide +kernel) c1599tl_closed c1599tr_closed
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 745089397
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10f30c010304ff000c0cf00fc00cc
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0fe0ffb03233f43fd3ff403e
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 873089397
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30040c10f040cc00c0cf00fc03cc
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300f80fe0ff8cf20ff4ffdc0c8ff2
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 1065089397
noncomputable def c1602tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff003330cc33c03f000c00f0c3c33f0
noncomputable def c1602tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0f073c13f070c13004f010304cc1
noncomputable def c1602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1602tll c1602tlr
noncomputable def c1602trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ecccb0f2cfc8ffd33f43fdcff7032
noncomputable def c1602trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c1602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1602trl c1602trr
noncomputable def c1602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1602tl c1602tr
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1602t⟩
theorem c1602tll_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tll.values = true := by
  decide +kernel
theorem c1602tlr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tlr.values = true := by
  decide +kernel
theorem c1602tl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1602tll c1602tlr (by decide +kernel) c1602tll_closed c1602tlr_closed
theorem c1602trl_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602trl.values = true := by
  decide +kernel
theorem c1602trr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602trr.values = true := by
  decide +kernel
theorem c1602tr_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1602trl c1602trr (by decide +kernel) c1602trl_closed c1602trr_closed
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1602tl c1602tr (by decide +kernel) c1602tl_closed c1602tr_closed
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 1129089397
noncomputable def c1603tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30070cc0f333cccfc0ff000c0cf00fc00cc
noncomputable def c1603tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3f04c3d3cf43c103070c133073c1
noncomputable def c1603tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1603tll c1603tlr
noncomputable def c1603trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ecccb0f2cfc8ffd33f43fdcff7032
noncomputable def c1603trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c1603tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1603trl c1603trr
noncomputable def c1603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1603tl c1603tr
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1603t⟩
theorem c1603tll_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tll.values = true := by
  decide +kernel
theorem c1603tlr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tlr.values = true := by
  decide +kernel
theorem c1603tl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1603tll c1603tlr (by decide +kernel) c1603tll_closed c1603tlr_closed
theorem c1603trl_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603trl.values = true := by
  decide +kernel
theorem c1603trr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603trr.values = true := by
  decide +kernel
theorem c1603tr_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1603trl c1603trr (by decide +kernel) c1603trl_closed c1603trr_closed
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1603tl c1603tr (by decide +kernel) c1603tl_closed c1603tr_closed
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 1193089397
noncomputable def c1604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30070cc0f333cccfc0ff000c0cf00fc00cc
noncomputable def c1604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3f04c3d3cf43c103070c133073c1
noncomputable def c1604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1604tll c1604tlr
noncomputable def c1604trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ec3c8cf2cfcb332cff4ffdc0c80f2
noncomputable def c1604trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33cff8333cccf0fe0cfb33e03f83fe
noncomputable def c1604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1604trl c1604trr
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1604t⟩
theorem c1604tll_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tll.values = true := by
  decide +kernel
theorem c1604tlr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tlr.values = true := by
  decide +kernel
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1604tll c1604tlr (by decide +kernel) c1604tll_closed c1604tlr_closed
theorem c1604trl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604trl.values = true := by
  decide +kernel
theorem c1604trr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604trr.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1604trl c1604trr (by decide +kernel) c1604trl_closed c1604trr_closed
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 1257089397
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f400c103f0430fd00f300fcc000c030f003fc03001
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0f33033cc03f3000f803fe0cff43ffd300c80ffe
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 2) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 1321089497
noncomputable def c1606tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1324b76ddc8bc9397b772004be5eddc8926477e52f249900074bc25e4001d2f1324e5eddc8000877c6eb0000376d790000077e5e4004580077900000000060249a00001804f16001de400023771bac
noncomputable def c1606tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9264fcbda949793f2f6a50001b6bc8053c580002010000000c8040003f2f201bc9277e5fc0979376d4ec4c9277e5fc097965ed4ec012eddb772249965ed4ec9264ddb53b00458000201
noncomputable def c1606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3239671422408) c1606tll c1606tlr
noncomputable def c1606trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2000058e22c80000e0b8b200003820009b6edb76f248003e510008f6edb7404580ef8e50117b6ee2d649e00efcad0116f6ee2d49796dbb6a525e4f6eda964996dbb6a5000803bf2b53248003e51
noncomputable def c1606trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12fb6ee51d32480ef967012e03be51d324edbb937bc93b6ee4dc04bbdbb9474c92f6ee4dd324bf2f937bc92fcbe4dd3248000a1f0008ddb56f80021df95bebc92000287ef24bdbb937
noncomputable def c1606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2516313965966) c1606trl c1606trr
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2515036518053) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6dbb7b7677e5f9780ef6edb97b40038000), (unpackWindows 10 3 5 0x249e009725e524c93c5808bbc9299240020000), c1606t⟩
theorem c1606tll_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tll.values = true := by
  decide +kernel
theorem c1606tlr_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tlr.values = true := by
  decide +kernel
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3239671422408) c1606tll c1606tlr (by decide +kernel) c1606tll_closed c1606tlr_closed
theorem c1606trl_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606trl.values = true := by
  decide +kernel
theorem c1606trr_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606trr.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2516313965966) c1606trl c1606trr (by decide +kernel) c1606trl_closed c1606trr_closed
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2515036518053) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 105089597
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0cf00fc03fc
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ffb03233f43fd3ff403e
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 169089597
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30040c10f040fc00c0cf00fc03fc
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ffb03233f43fd3ff403e
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 233089597
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0cf00fc03fc
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0fe0ffb03233f43fd3ff403e
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 425089597
noncomputable def c1610tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f30fc3fc033cccf0cf00fc333000c03303cc33f0
noncomputable def c1610tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf43c1cf04fc103070c1cff0c013c04cc1
noncomputable def c1610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1610tll c1610tlr
noncomputable def c1610trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb332c3cb3f2cff4ffdc3f4cfd0ff7032
noncomputable def c1610trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c30ffb3feccf80fec3f80c3
noncomputable def c1610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1610trl c1610trr
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1610t⟩
theorem c1610tll_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tll.values = true := by
  decide +kernel
theorem c1610tlr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tlr.values = true := by
  decide +kernel
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1610tll c1610tlr (by decide +kernel) c1610tll_closed c1610tlr_closed
theorem c1610trl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trl.values = true := by
  decide +kernel
theorem c1610trr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trr.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1610trl c1610trr (by decide +kernel) c1610trl_closed c1610trr_closed
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 489089597
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f430103043c103f03fc00c0cf00fc0c01
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c300f80fe0ff80f20ff4ffdc0c83f2
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 553089597
noncomputable def c1612tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ff003f30fc33c03f000c00f0c3c33f0
noncomputable def c1612tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf73c13f04c3dc304cc13004f0103043c1
noncomputable def c1612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1612tll c1612tlr
noncomputable def c1612trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf8f32c3cb3f2c0c83320ff73fd3ff7332
noncomputable def c1612trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3cff83c3cf0f0fe0cfb33e03f83fe
noncomputable def c1612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1612trl c1612trr
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1612t⟩
theorem c1612tll_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tll.values = true := by
  decide +kernel
theorem c1612tlr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tlr.values = true := by
  decide +kernel
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1612tll c1612tlr (by decide +kernel) c1612tll_closed c1612tlr_closed
theorem c1612trl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612trl.values = true := by
  decide +kernel
theorem c1612trr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612trr.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1612trl c1612trr (by decide +kernel) c1612trl_closed c1612trr_closed
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 617089597
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd0c3f43cfd003043c010fc040fc103ff03ff000ff03cf0000c030f003fc03001
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc30300c0f0303ff80c3e00ff8000333fc8cf3230fc8c03203ff43ffd330c8003e
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 2) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 809089597
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0cf00fc03fc
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ffb03233f43fd3ff403e
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 1065089597
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0cf00fc03fc
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ffb03233f43fd3ff403e
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 1129089597
noncomputable def c1616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0cf00fc03fc
noncomputable def c1616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ffb03233f43fd3ff403e
noncomputable def c1616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1616tl c1616tr
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1616t⟩
theorem c1616tl_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tl.values = true := by
  decide +kernel
theorem c1616tr_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616tr.values = true := by
  decide +kernel
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1616tl c1616tr (by decide +kernel) c1616tl_closed c1616tr_closed
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 1193089597
noncomputable def c1617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30040c10f040fc00c0cf00fc03fc
noncomputable def c1617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ff83f20ff4ffdc0c803e
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1617t⟩
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tl.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tr.values = true := by
  decide +kernel
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 1257089597
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040fc00c0cf00fc03fc
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ffb03233f43fd3ff403e
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 41105217
noncomputable def c1619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fe00f80fec0c83fd3ff43f230f40c10f043f000c0cf03004cfd
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  decide +kernel
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 105113237
noncomputable def c1620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0f0c0c10ff703203303cc00c0cf00030c01
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1620t⟩
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  decide +kernel
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 105113597
noncomputable def c1621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fdc0c803e0ff0c0100c0cf003f00c1
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1621t⟩
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  decide +kernel
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 169113217
noncomputable def c1622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff703200f80c100c0cf030040fd
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1622t⟩
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  decide +kernel
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 7913113217
noncomputable def c1623tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc0c013c04f3000c0330ccc0cf0
noncomputable def c1623tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc3f4cfd0ff4f3d3304fc130f40fd
noncomputable def c1623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1623tll c1623tlr
noncomputable def c1623trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec0f833eccfb3f2c0cb332c3c803e
noncomputable def c1623trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f3c30ffb3fe0f0cfc3
noncomputable def c1623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1623trl c1623trr
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1623t⟩
theorem c1623tll_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tll.values = true := by
  decide +kernel
theorem c1623tlr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tlr.values = true := by
  decide +kernel
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1623tll c1623tlr (by decide +kernel) c1623tll_closed c1623tlr_closed
theorem c1623trl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623trl.values = true := by
  decide +kernel
theorem c1623trr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623trr.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1623trl c1623trr (by decide +kernel) c1623trl_closed c1623trr_closed
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 10473113217
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fd0f3f4303d0ccf43f3d0c00400c1000c030f0033c003c1
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf00f3c03fe03f0c00cf000f800fe300c8033203cc80cfe
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 2) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 20713113217
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f4c0100c0cf00fc00c1
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fe3ff703200f83fe
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 23273113217
noncomputable def c1626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fec0c83f200f83fe
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1626t⟩
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tl.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tr.values = true := by
  decide +kernel
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 7977113217
noncomputable def c1627tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13fc0c013c04f3000c0330ccc0cf0
noncomputable def c1627tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff70fd33f4f3d3304fc130f40fd
noncomputable def c1627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1627tll c1627tlr
noncomputable def c1627trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e00fb03e0cfb0f23ff7032cccb3f2
noncomputable def c1627trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cfc3cff83c3cf0c0cf
noncomputable def c1627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1627trl c1627trr
noncomputable def c1627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1627tl c1627tr
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1627t⟩
theorem c1627tll_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tll.values = true := by
  decide +kernel
theorem c1627tlr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tlr.values = true := by
  decide +kernel
theorem c1627tl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1627tll c1627tlr (by decide +kernel) c1627tll_closed c1627tlr_closed
theorem c1627trl_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627trl.values = true := by
  decide +kernel
theorem c1627trr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627trr.values = true := by
  decide +kernel
theorem c1627tr_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1627trl c1627trr (by decide +kernel) c1627trl_closed c1627trr_closed
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1627tl c1627tr (by decide +kernel) c1627tl_closed c1627tr_closed
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 10537113217
noncomputable def c1628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff4303d0ccf43f3d0c00400c1000c030f0033c003c1
noncomputable def c1628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf03f0c00cf0333c00fe00cc80f32000f80cfe
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c1628t⟩
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tl.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tr.values = true := by
  decide +kernel
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 16937113217
noncomputable def c1629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303200f8ffdf3f43fdfff7c010307cf000c0cf03007c3d
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffffe0f0fcfef0f8cfe3ff80ff
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1629t⟩
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tl.values = true := by
  decide +kernel
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 20777113217
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f4c0100c0cf00fc00c1
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fe3ff703200f83fe
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 23337113217
noncomputable def c1631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0fec0c83f200f83fe
noncomputable def c1631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1631tl c1631tr
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1631t⟩
theorem c1631tl_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tl.values = true := by
  decide +kernel
theorem c1631tr_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631tr.values = true := by
  decide +kernel
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1631tl c1631tr (by decide +kernel) c1631tl_closed c1631tr_closed
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 2985113217
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x91d36ab578980074b55e2da8ea29578b00078a55e2c78ea29400200edaad0000000c804045ea3a6e00116000080404580076900000000060000036ae180011678e9b8000055c3201
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22f003c756c8bc4751d5b22f003a6d3c0001db57130001a6d5c4c8bc4749b4f22f003b6758002000058e0008dab9638045e9b5c395e27a8e92d40459db5c3922c80000e088bc474d9d6
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1617489536181) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a8e8f1d69b53b6b1d44078b6ae8e9a03b40038000), (unpackWindows 4 3 5 0x22f0022c0020000), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 2) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1617489536181) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 4265113217
noncomputable def c1633tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1177f75da40459db7d41d63003b6f3400200edbad0001780c8075898000a9d5ea6001d2d7189800020172f4dbfbb800458000201c626001da4000000001800000dbc0600045800769022f4dbfbb800000003201
noncomputable def c1633tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5eb076dfd8dcbd00e9c4f5eb0005713c0001db781322dcdbf97d9cb736fe5f622f403a713c8bd00ed9de5eb0001e69b58c00009d6000800016396e59db7d7922c80000e0b13200003820008dbc1639cbd00ed9de
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1573534947177) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1b7f1db76de003b40038000), (unpackWindows 11 3 5 0xe5e88bd2f58d6318c4dcb7116e5b96022c0020000), c1633t⟩
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tl.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633tr.values = true := by
  decide +kernel
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 2) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1573534947177) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 5545113217
noncomputable def c1634tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x43400001005035e3db4a1707223400073de1e716000221600000000000c0000003db483000043400073c40435e3db4a170
noncomputable def c1634tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x35e7002218964010d1cf6de493503473db7925e7220073db3500001b4831005c88d00001e210001001cf6cd4d7950001cb3d
noncomputable def c1634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50177) c1634tll c1634tlr
noncomputable def c1634trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x79c8800083618435e0073d56e40d7801cf55b8000400000d0e35035b4a141e443440000070288d7800001c0800043db48d0e
noncomputable def c1634trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x35e7073db4a2c435e0072dc5740d7801cb715de7160000181f40d40f6d23619c598000008030000073db484cd79c0001d62f
noncomputable def c1634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 74011911687558) c1634trl c1634trr
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1157177561209) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x1cf6cf6d20073c00080001c0000), (unpackWindows 12 3 6 0x79c89035e10d78d79c79c59035010d41c88d35034010d000100000), c1634t⟩
theorem c1634tll_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tll.values = true := by
  decide +kernel
theorem c1634tlr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tlr.values = true := by
  decide +kernel
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50177) c1634tll c1634tlr (by decide +kernel) c1634tll_closed c1634tlr_closed
theorem c1634trl_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634trl.values = true := by
  decide +kernel
theorem c1634trr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634trr.values = true := by
  decide +kernel
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 74011911687558) c1634trl c1634trr (by decide +kernel) c1634trl_closed c1634trr_closed
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1157177561209) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 8105113217
noncomputable def c1635tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5da2001d2d57689d344b50001370c80400200ed9ad00089a366b4045d1346d801160000804045800769000000000600000366e180011674d1b600000003201
noncomputable def c1635tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8bb00e9a4722ec9a2691c8bb268d8ce000076cdc4c00051b371300080001638002366e58e011676cece4045d1b3b3922c80000e088bb00ed8ce
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1608684618933) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x144d0e9a51b33b66d9b934680ed4d1203a40038000), (unpackWindows 4 3 5 0x22ec022c0020000), c1635t⟩
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tl.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tr.values = true := by
  decide +kernel
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1608684618933) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 9385113217
noncomputable def c1636tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fdcc0f730fd0cf0400c1033043fc10cc043ff00c00430f0000c00f300cfc03f01
noncomputable def c1636tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3033cc3cf33ff8c0fe30ff80fc3000f8c3f233fc8c03203ff73ffd303c80f3e
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1636t⟩
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tl.values = true := by
  decide +kernel
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tr.values = true := by
  decide +kernel
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 15785113217
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fd00ff433c10ff07303d0c00400c1000c00f300c3c00cc1
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffccffe03f0cc0ff03cf8c0fecfff4c032000f8c3fe
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 17065113217
noncomputable def c1638tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1570c806f7880002010000000c806f7880076900000000060000036ae1800116001da400458000201
noncomputable def c1638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22c80000e0b17b80edac5ddee03b6b16fb880074b5dde2000267400200edaad5e22001d2d40459db5c39
noncomputable def c1638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3399600834973) c1638tll c1638tlr
noncomputable def c1638trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc5f603b635b77b80008ce22f003b635afbb80078a60008000163800236ae58e5e2e001e29b17b80008ce
noncomputable def c1638trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbeee76d777efbb8013bc75e2e76d777f77d80e9bc7000076d5c4c8bc00e9bc7c5f603a6f1d78b8013bc7
noncomputable def c1638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3813260843222) c1638trl c1638trr
noncomputable def c1638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3234647245698) c1638tl c1638tr
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db56d5c03b40038000), (unpackWindows 11 3 5 0x1bbef17d9178beeebc5f77be2f7bde2022c0020000), c1638t⟩
theorem c1638tll_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tll.values = true := by
  decide +kernel
theorem c1638tlr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tlr.values = true := by
  decide +kernel
theorem c1638tl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3399600834973) c1638tll c1638tlr (by decide +kernel) c1638tll_closed c1638tlr_closed
theorem c1638trl_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trl.values = true := by
  decide +kernel
theorem c1638trr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638trr.values = true := by
  decide +kernel
theorem c1638tr_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3813260843222) c1638trl c1638trr (by decide +kernel) c1638trl_closed c1638trr_closed
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 2) c1638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3234647245698) c1638tl c1638tr (by decide +kernel) c1638tl_closed c1638tr_closed
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 20905113217
noncomputable def c1639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fd00ff43fc10330433c1cc0f43ff00c00430f0000c00f300cfc000c1
noncomputable def c1639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff33ff80fc3303fc0f3e303f8c03203ff73ffd000f8c3fe
noncomputable def c1639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1639tl c1639tr
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1639t⟩
theorem c1639tl_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tl.values = true := by
  decide +kernel
theorem c1639tr_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639tr.values = true := by
  decide +kernel
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 2) c1639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1639tl c1639tr (by decide +kernel) c1639tl_closed c1639tr_closed
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 22185113217
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fd00ff433c10ff07303d0c00400c1000c00f300c3c00cc1
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffccffe03f0cc0ff03cf8c0fecfff4c032000f8c3fe
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 2) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 8169113217
noncomputable def c1641tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0103043013fc0c01cc04cf00fc333000c03303cc33f0
noncomputable def c1641tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f43fd3cf40fdc3f4c3d0cf73c133043c13f0733d
noncomputable def c1641tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1641tll c1641tlr
noncomputable def c1641trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf80fe00fb03e0cfb0f20fcb3323ff703203cb3f2
noncomputable def c1641trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf3f0c0cfc33ccc30f0c0c30ffb3fec30f3c3
noncomputable def c1641tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1641trl c1641trr
noncomputable def c1641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1641tl c1641tr
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1641t⟩
theorem c1641tll_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tll.values = true := by
  decide +kernel
theorem c1641tlr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tlr.values = true := by
  decide +kernel
theorem c1641tl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1641tll c1641tlr (by decide +kernel) c1641tll_closed c1641tlr_closed
theorem c1641trl_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641trl.values = true := by
  decide +kernel
theorem c1641trr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641trr.values = true := by
  decide +kernel
theorem c1641tr_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1641trl c1641trr (by decide +kernel) c1641trl_closed c1641trr_closed
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 1) c1641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1641tl c1641tr (by decide +kernel) c1641tl_closed c1641tr_closed
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 10729113217
noncomputable def c1642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff43cfd00ff43f3d0c0f4333d0c3f403c103c0400c103fc000300c3c00cf00c0040fc1
noncomputable def c1642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf0333c03cf03f0c03fe03ff800cf003f80ff2000f80f32300c8033200fc80cfe
noncomputable def c1642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1642tl c1642tr
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1642t⟩
theorem c1642tl_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tl.values = true := by
  decide +kernel
theorem c1642tr_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642tr.values = true := by
  decide +kernel
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 2) c1642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1642tl c1642tr (by decide +kernel) c1642tl_closed c1642tr_closed
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 20969113217
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c130f4cfd300430100c0cf00fc00c1
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0ff83c303fc03ec0c80f20fc80fe
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 23529113217
noncomputable def c1644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c130f4cfd300430100c0cf00fc00c1
noncomputable def c1644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0ff83c303fc03ec0c80f20fc80fe
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1644t⟩
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tl.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tr.values = true := by
  decide +kernel
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 3113113217
noncomputable def c1645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf43f3d0c0f4033d0ccf400c100f040cf0000c030f00c004003d
noncomputable def c1645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c00c30330c0fc3000f800fe300c8033203cc80cfe
noncomputable def c1645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1645tl c1645tr
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1645t⟩
theorem c1645tl_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tl.values = true := by
  decide +kernel
theorem c1645tr_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645tr.values = true := by
  decide +kernel
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 2) c1645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1645tl c1645tr (by decide +kernel) c1645tl_closed c1645tr_closed
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 4393113217
noncomputable def c1646tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e78c8075898000a9d0000000c8040458000201c626000080400040e320126277f75ba09898007690c626001da400005fcf180000000006000005e071800116001da43189dfdd6e8
noncomputable def c1646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9899db7d79c62676df5e758c7badbcdd63003b6f3404c7badbcdd626dbfabd49899db7d412627d6df5067a9dfdd4b5000803b6eb67a980074b50116dbfaaf404c00edbcd
noncomputable def c1646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18713873053) c1646tll c1646tlr
noncomputable def c1646trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x130dbfa75b58c36fe9d6d630000275a7ac00079a69eb17f7669804c36f09d600097f3d638002000058e0009781d63b1320000382c627d6df5e48b200003820000dbc0e0800036fe792
noncomputable def c1646trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x275b7f639eb1d6dfd8c0021db7f639eb0005713e7ac5fd5c4f9eb076dfd8c0025fd5c2fc4f403a713c0001db7813c4f5eeb677b13d36feee2000978570bf13d7ba9c4f
noncomputable def c1646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3383629896158) c1646trl c1646trr
noncomputable def c1646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 655508602233) c1646tl c1646tr
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xdbfafeef5b73b6edbc2fe7fbad01db781c0038000), (unpackWindows 9 3 5 0x627a9eb1ac6004c63132626022c0020000), c1646t⟩
theorem c1646tll_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tll.values = true := by
  decide +kernel
theorem c1646tlr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tlr.values = true := by
  decide +kernel
theorem c1646tl_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18713873053) c1646tll c1646tlr (by decide +kernel) c1646tll_closed c1646tlr_closed
theorem c1646trl_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646trl.values = true := by
  decide +kernel
theorem c1646trr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646trr.values = true := by
  decide +kernel
theorem c1646tr_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3383629896158) c1646trl c1646trr (by decide +kernel) c1646trl_closed c1646trr_closed
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 2) c1646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 655508602233) c1646tl c1646tr (by decide +kernel) c1646tl_closed c1646tr_closed
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 5673113217
noncomputable def c1647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd000c803c10c0f43f3d033c03001000c000f00c3c000c1
noncomputable def c1647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0333c0fc30003c0f0f033f8000303cc8003e003f803c3
noncomputable def c1647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1647tl c1647tr
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1647t⟩
theorem c1647tl_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tl.values = true := by
  decide +kernel
theorem c1647tr_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647tr.values = true := by
  decide +kernel
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 2) c1647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1647tl c1647tr (by decide +kernel) c1647tl_closed c1647tr_closed
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 8233113217
noncomputable def c1648tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc10c30730c1cc0040cf00c00400c10c3c03f30cfcc03330000c00330cccc330f0
noncomputable def c1648tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccfdcc3f40cfd0fcf4333dcccf73f3d0c0f43fc1cff0433c1cf30403c1ccf07303d
noncomputable def c1648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1648tll c1648tlr
noncomputable def c1648trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfe003f8c0fe03cf8033e30cf8cf3e000f8c03203ccb33fd00ff4c3fdcfff4c03e
noncomputable def c1648trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf0333c00cf3033ccccf0ff0f33c303f0c03c330ff8cffe0cf0f3fc3
noncomputable def c1648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c1648trl c1648trr
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1648t⟩
theorem c1648tll_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tll.values = true := by
  decide +kernel
theorem c1648tlr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tlr.values = true := by
  decide +kernel
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1648tll c1648tlr (by decide +kernel) c1648tll_closed c1648tlr_closed
theorem c1648trl_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trl.values = true := by
  decide +kernel
theorem c1648trr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648trr.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c1648trl c1648trr (by decide +kernel) c1648trl_closed c1648trr_closed
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 2) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 9513113217
noncomputable def c1649tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c04300100c0403f0000c030f0033c00ff0
noncomputable def c1649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff43cfd00ff43f3d00f040fc10c0f430fd
noncomputable def c1649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1649tll c1649tlr
noncomputable def c1649tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c0ccf00f3c0fc300ff80ffe0033c00fe03fc8003e033c8c03203cc800f200fc80cfe
noncomputable def c1649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1649tl c1649tr
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1649t⟩
theorem c1649tll_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tll.values = true := by
  decide +kernel
theorem c1649tlr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tlr.values = true := by
  decide +kernel
theorem c1649tl_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1649tll c1649tlr (by decide +kernel) c1649tll_closed c1649tlr_closed
theorem c1649tr_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649tr.values = true := by
  decide +kernel
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 2) c1649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1649tl c1649tr (by decide +kernel) c1649tl_closed c1649tr_closed
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 10793113217
noncomputable def c1650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3d00f04303d0ccf43001000c030f0033c000c1
noncomputable def c1650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf033f80fc30033c003e300c8033203cc800fe
noncomputable def c1650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1650tl c1650tr
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1650t⟩
theorem c1650tl_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tl.values = true := by
  decide +kernel
theorem c1650tr_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650tr.values = true := by
  decide +kernel
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 2) c1650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1650tl c1650tr (by decide +kernel) c1650tl_closed c1650tr_closed
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 12073113217
noncomputable def c1651tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c010cfc03ff00c0040cf0000c000f00c3c03cf0
noncomputable def c1651tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff4333d0fcf4303d0fc0400c100f043c3d
noncomputable def c1651tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c1651tll c1651tlr
noncomputable def c1651trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f233cc8c0f2333c8c332300c80c32330c80f32
noncomputable def c1651trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0fc30033c0cfe000f80c3e003f80303
noncomputable def c1651tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1651trl c1651trr
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1651t⟩
theorem c1651tll_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tll.values = true := by
  decide +kernel
theorem c1651tlr_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tlr.values = true := by
  decide +kernel
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c1651tll c1651tlr (by decide +kernel) c1651tll_closed c1651tlr_closed
theorem c1651trl_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651trl.values = true := by
  decide +kernel
theorem c1651trr_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651trr.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1651trl c1651trr (by decide +kernel) c1651trl_closed c1651trr_closed
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 2) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 15913113217
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf403c10c0f43001000c030f0033c000c1
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc0fc3003fc00fe300c80f32000f80cfe
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 2) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 17193113217
noncomputable def c1653tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf04f3c13c007f00100307f0f0033c330f0000c030f03c3c03001
noncomputable def c1653tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3dcc3f43f3dcfcf4ff3dcc0f4f03d3ff07ffc10c0f7f03d
noncomputable def c1653tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259009) c1653tlll c1653tllr
noncomputable def c1653tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fdcfff433fdccff4f3fdff3f403fdfc3f73cfd3f3f7c3fd
noncomputable def c1653tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ecfcfb303e3c0fbf03e03cc8003effff4c032f00c8303e
noncomputable def c1653tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1653tlrl c1653tlrr
noncomputable def c1653tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1653tll c1653tlr
noncomputable def c1653trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcfeff3f80cfef33fb3cfecc3f8f0feffcf800fef03fbf0fe
noncomputable def c1653trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc33ff0f3ffe3fffbfffefcffbcffe0cffb33fe3cff83ffe
noncomputable def c1653trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c1653trll c1653trlr
noncomputable def c1653trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cff3f3fc0cfff33fc3cffcc3fcf0ff003ffc0ff0c3fff0ff
noncomputable def c1653trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffffffffcfff0ffff3fff3cffff3fff0ffc33ffccffc0fff
noncomputable def c1653trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261375) c1653trrl c1653trrr
noncomputable def c1653tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262083) c1653trl c1653trr
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0xfcfcc3f00), c1653t⟩
theorem c1653tlll_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tlll.values = true := by
  decide +kernel
theorem c1653tllr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tllr.values = true := by
  decide +kernel
theorem c1653tll_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259009) c1653tlll c1653tllr (by decide +kernel) c1653tlll_closed c1653tllr_closed
theorem c1653tlrl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tlrl.values = true := by
  decide +kernel
theorem c1653tlrr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tlrr.values = true := by
  decide +kernel
theorem c1653tlr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1653tlrl c1653tlrr (by decide +kernel) c1653tlrl_closed c1653tlrr_closed
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1653tll c1653tlr (by decide +kernel) c1653tll_closed c1653tlr_closed
theorem c1653trll_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trll.values = true := by
  decide +kernel
theorem c1653trlr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trlr.values = true := by
  decide +kernel
theorem c1653trl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c1653trll c1653trlr (by decide +kernel) c1653trll_closed c1653trlr_closed
theorem c1653trrl_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trrl.values = true := by
  decide +kernel
theorem c1653trrr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trrr.values = true := by
  decide +kernel
theorem c1653trr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261375) c1653trrl c1653trrr (by decide +kernel) c1653trrl_closed c1653trrr_closed
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262083) c1653trl c1653trr (by decide +kernel) c1653trl_closed c1653trr_closed
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 2) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 18473113217
noncomputable def c1654tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30430013c007f0013c3c3f0f0000c030f0cc3c00cf0
noncomputable def c1654tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fdcc0f43f3dcfcf7ffc13cf07f3c13ff04303d
noncomputable def c1654tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c1654tlll c1654tllr
noncomputable def c1654tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccb3ffd300cbc032ccff4f3fd00ff7c3fd0cff7f3fd
noncomputable def c1654tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfecfcf8ff3effcfbf03e0c0fb303e3c0f83f3e
noncomputable def c1654tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1654tlrl c1654tlrr
noncomputable def c1654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c1654tll c1654tlr
noncomputable def c1654trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff0cf3c3fcf0c0fc3f3ff8f003033fbccfef0ffbf003
noncomputable def c1654trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcfcfcff3fffcfff03f0c0ff303f3c0fc3f3f
noncomputable def c1654trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262083) c1654trll c1654trlr
noncomputable def c1654trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ffcf3fcfcffff3fc0cffcc3fcf0fffc3ffccff
noncomputable def c1654trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff0ffff3fff3fffc0fffccffcf3fffcfffcfff
noncomputable def c1654trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13311) c1654trrl c1654trrr
noncomputable def c1654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c1654trl c1654trr
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0xfcfcc3f00), c1654t⟩
theorem c1654tlll_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tlll.values = true := by
  decide +kernel
theorem c1654tllr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tllr.values = true := by
  decide +kernel
theorem c1654tll_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c1654tlll c1654tllr (by decide +kernel) c1654tlll_closed c1654tllr_closed
theorem c1654tlrl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tlrl.values = true := by
  decide +kernel
theorem c1654tlrr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tlrr.values = true := by
  decide +kernel
theorem c1654tlr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1654tlrl c1654tlrr (by decide +kernel) c1654tlrl_closed c1654tlrr_closed
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c1654tll c1654tlr (by decide +kernel) c1654tll_closed c1654tlr_closed
theorem c1654trll_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trll.values = true := by
  decide +kernel
theorem c1654trlr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trlr.values = true := by
  decide +kernel
theorem c1654trl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262083) c1654trll c1654trlr (by decide +kernel) c1654trll_closed c1654trlr_closed
theorem c1654trrl_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trrl.values = true := by
  decide +kernel
theorem c1654trrr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trrr.values = true := by
  decide +kernel
theorem c1654trr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13311) c1654trrl c1654trrr (by decide +kernel) c1654trrl_closed c1654trrr_closed
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c1654trl c1654trr (by decide +kernel) c1654trl_closed c1654trr_closed
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 2) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 21033113217
noncomputable def c1655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3f403fd0fcf40fc10c0f430fd003040ff00c0040cf0000c030f000fc003c1
noncomputable def c1655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff03ffc00ff03ff80fc3033fc00fe033f80f320fff4c032000f803fe
noncomputable def c1655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1655tl c1655tr
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1655t⟩
theorem c1655tl_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tl.values = true := by
  decide +kernel
theorem c1655tr_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655tr.values = true := by
  decide +kernel
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 2) c1655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1655tl c1655tr (by decide +kernel) c1655tl_closed c1655tr_closed
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 22313113217
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf403c10c0f43001000c030f0033c000c1
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc0fc3003fc00fe300c80f32000f80cfe
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 2) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 23593113217
noncomputable def c1657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff433fd0c3f4303d0fcf43cfd00f043001003040cf0000c030f003fc00fc1
noncomputable def c1657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff003fc0ffe03f0c0cff033f8003e003f803f2300c80f3203fc803fe
noncomputable def c1657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1657tl c1657tr
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1657t⟩
theorem c1657tl_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tl.values = true := by
  decide +kernel
theorem c1657tr_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657tr.values = true := by
  decide +kernel
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 2) c1657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1657tl c1657tr (by decide +kernel) c1657tl_closed c1657tr_closed
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 24873113217
noncomputable def c1658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd00f04303d0fcf43001000c030f0033c000c1
noncomputable def c1658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc0fc3003fc0cfe03cc8003e003f803c3
noncomputable def c1658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1658tl c1658tr
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1658t⟩
theorem c1658tl_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tl.values = true := by
  decide +kernel
theorem c1658tr_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658tr.values = true := by
  decide +kernel
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 2) c1658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1658tl c1658tr (by decide +kernel) c1658tl_closed c1658tr_closed
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 617113217
noncomputable def c1659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff43f010030403fd0ffc03001000c030f00f3c03c01
noncomputable def c1659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c00030300c0f0333fc8003e330c8cf3230fc80c3e
noncomputable def c1659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1659tl c1659tr
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1659t⟩
theorem c1659tl_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tl.values = true := by
  decide +kernel
theorem c1659tr_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659tr.values = true := by
  decide +kernel
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 2) c1659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1659tl c1659tr (by decide +kernel) c1659tl_closed c1659tr_closed
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 745113237
noncomputable def c1660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1c0307f3ccccf30f3cc0c004c0ccf033330f0000c030f0c003033cc
noncomputable def c1660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcc3ff333fcfcff3cffcc003e03fcfc3fdc0ff4c3fd300cb0ff3
noncomputable def c1660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1660tl c1660tr
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1660t⟩
theorem c1660tl_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tl.values = true := by
  decide +kernel
theorem c1660tr_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660tr.values = true := by
  decide +kernel
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 2) c1660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1660tl c1660tr (by decide +kernel) c1660tl_closed c1660tr_closed
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 745113337
noncomputable def c1661tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c010fc0433cc0ff3030010f3c03ff0000c00c300c3c00f0c
noncomputable def c1661tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcccff2000f80c3e330c8cf3200ff40ffd300c8c3f2
noncomputable def c1661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1661tl c1661tr
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1661t⟩
theorem c1661tl_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tl.values = true := by
  decide +kernel
theorem c1661tr_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661tr.values = true := by
  decide +kernel
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 2) c1661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1661tl c1661tr (by decide +kernel) c1661tl_closed c1661tr_closed
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 745113357
noncomputable def c1662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304003d0f0043fcc0c0043f010fc30300c0f0303cf0000c030f00ffc033cc
noncomputable def c1662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf303fcc0c3e33fc8003e003cccc3233cc80ffd03cf403fd300c8c3f2
noncomputable def c1662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c1662tl c1662tr
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1662t⟩
theorem c1662tl_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tl.values = true := by
  decide +kernel
theorem c1662tr_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662tr.values = true := by
  decide +kernel
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 2) c1662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c1662tl c1662tr (by decide +kernel) c1662tl_closed c1662tr_closed
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 745113557
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fdc0c803e3ff0c0100c0cf033f00c1
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 8489113217
noncomputable def c1664tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ea764d92d400780ed8d55ea6001d2d400200edaad00089b36ab57a99d364b50000000c804045d9366e8011600008040458007690000000006000003638180011674d9ba00004703201
noncomputable def c1664tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8bd00e9b4f22f49b26d3c0001db1c3f000076d5e4c00059b5793000166c70fc002363858e22f403b67188b20000382011676c7584045d9b1d61000800016388bd26cd9c6
noncomputable def c1664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2053953749) c1664tl c1664tr
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8e2c9b1d36b36276c536680ed4d9203a40038000), (unpackWindows 4 3 5 0x22f4022c0020000), c1664t⟩
theorem c1664tl_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tl.values = true := by
  decide +kernel
theorem c1664tr_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664tr.values = true := by
  decide +kernel
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 2) c1664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2053953749) c1664tl c1664tr (by decide +kernel) c1664tl_closed c1664tr_closed
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 11049113217
noncomputable def c1665tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd0cff4303d0ccf43f3d0c00400c1000c030f0033c003c1
noncomputable def c1665tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c0ff30033c0ccf000f800fe300c8033203cc80cfe
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1665t⟩
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tl.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665tr.values = true := by
  decide +kernel
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 2) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 21289113217
noncomputable def c1666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43c130f4c0100c0cf00fc00c1
noncomputable def c1666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fe3ff703200f83fe
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1666t⟩
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tl.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tr.values = true := by
  decide +kernel
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 23849113217
noncomputable def c1667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f303fc0fec0c83f200f83fe
noncomputable def c1667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1667tl c1667tr
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1667t⟩
theorem c1667tl_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tl.values = true := by
  decide +kernel
theorem c1667tr_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667tr.values = true := by
  decide +kernel
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1667tl c1667tr (by decide +kernel) c1667tl_closed c1667tr_closed
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 23913113217
noncomputable def c1668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffdf0f4cfdf3f40c10f043f000c0cf03004c3d
noncomputable def c1668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff0fcc0ff33fccfe0ff803ec0c83f203f8ffe
noncomputable def c1668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1668tl c1668tr
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1668t⟩
theorem c1668tl_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tl.values = true := by
  decide +kernel
theorem c1668tr_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668tr.values = true := by
  decide +kernel
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1668tl c1668tr (by decide +kernel) c1668tl_closed c1668tr_closed
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
