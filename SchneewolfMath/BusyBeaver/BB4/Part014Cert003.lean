import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def c389M : Machine 4 := unpackMachine4 18626369247
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x58d0000a391d0f6163400028e47435d3d809b4215160435d3c00000986c48d74f00000261b1d3d82800028de1c0000040000a378d0010d24000000200000000000000080182872400000020058d74f000000080000000026d085458
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0xd74f60009b416290000160026d084d4000000009b416113d82870000028c9400043400000a3250000000000021004000001b4215040174f60a00009b41e000163400026d0903d858d00009b4240d74f60000000a09
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1099514171512) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x1600009b3509d3d85800026cd426163640000026e35d3d8280000007020000040000003428000478000009b8d3d829e0000026e34435d3db4215126101635d0000028cf5858d7400000a33d48d74f6d08544984058d90000009b8d
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x434009b41d8774f48d0026d0761cf48d7400026cf4300058d00000275bcf61634000009d6f01635d0000003c2d858d74000000f0b35d3d209b4213548f60a1c00000090300010d000000240c010d7400026cf43
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1109930822994) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2106986985644368181) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 6 0x9b42100009b0026d0000002000000), (unpackWindows 18 4 6 0x61635d01635d3d235d00435d35d3d874f61600001635d3d248d74f10d74f3d858d00058d74f48d00010d74f60a3d8287000004000000), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 3) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 3) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 3) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1099514171512) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 3) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 3) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 3) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1109930822994) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 3) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2106986985644368181) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 21186369247
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f30f403203c80010c040c00003c00033003d
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 22466369247
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d000430100f43c00003c0003000cc
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3f20ff403203c8c33
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 25026369247
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc04003d0c3303ccc000040cc00f30000c000000f0000c30000cc
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff00fcc303f0ccfc00f2033c8c33d0c0f4033d000c83033
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 709569267
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200380010003c000330c3d
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 712769267
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200380010003c000330c3d
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 715969267
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200380010003c000330c3d
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 725569267
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200380010003c000330c3d
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 728769267
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200380010003c000330c3d
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 731969267
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200380010003c000330c3d
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 744769267
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3330f4032c0c8001c0040cc0003c00c330c01
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 747969267
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03e30ccc32f0f403200fb001f330001c330000f0000cc3330c3d
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 751169267
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03200f80010003c000330c3d
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 760769267
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330f403200f80010003c0003300c1
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 767169267
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300f8032c0c8c33c0070cc0004c0c0003c000330c3d
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 3266369287
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03230cc0010003c000330c3d
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 4546369287
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03230cc0010003c000330c3d
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 10946369287
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03230cc0010003c000330c3d
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 16066369287
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f30f4032c0c8001c0040cc0003c00c330c01
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 17346369287
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffc3300fcc32f0f403230cf001f330001c330000f0000cc3330c3d
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 706369327
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c0030c0cf033f000003c000c03cc0
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc333ccc0320004c3d3cf4332
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 3266369347
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3c8c3300c8f0130f40f20c04001c0040cc0003c00c333301
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 4546369347
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0f230cf03230f403203cb301c004301c330000f0000cc0004f01
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 16066369347
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d3c00403013cc07c0cc00000f000003300001
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ff30330c0ffc0f2000cbc032003c83033
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 17346369347
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf7c3d0cf4301f33000130f40ccf033f0c0300000f003f00f300ccc
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffcf3fccccf330ffc33f3c8c33fcc8032f0c833203c8f33
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 709569367
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0f7f0010c0f730010000430013c004c0ccfc03000cc3c000000030003c0003c033c0cc
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cc30f33c3cc30333c03bf00ecc0cc300e3cccbf3320ccc8c032f00c80332ccccb300e
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 712769367
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4032c3070010304c3df3330cc3333c0c0003c000330001
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cff0ecc38f0e30ccc0ef03bf32ccc8f32003830e
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 715969367
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00cb303d00004303d000c800cc30330f00c00000f000fc033c0cc
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f3fc3cf3033fc03830330c3cc300ecc038f3320cccb3332fccc8f00e
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 2) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 725569367
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf300c833230380cc000400c0003c00f030c3d
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 731969367
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf30cc800e303800130f7c0c0003c000330032
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 741569367
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cc0320cc8c3e03300010003c00f030c3d
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 744769367
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3df304c3df0070013004cc1f3330cc3333c0c0003c000330001
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf33cf833eccfbf3e30fbf32c0fb332c0c83323ccbc3e
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 751169367
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc800130f7c3d0330ccc0003c00f033ccc
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 757569367
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cc0320cc8c3e03300010003c00f030c3d
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 4546369387
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c04301cc0400103330ccc007c0c3303cc00300000f003f00c303f0c
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccf3303f33330cc3333ccc0f20ccb33200c833dccf4f3dc0cb0f2
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 17346369387
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf303c0cfc300c00003c00fc00cc0
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3df3300010c07c3d
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3c8c33f0cc0f2f0c8332fcc8cf2
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ffccccf3f3cfc3f
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 22466369387
noncomputable def c425tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f03cc00f000c00003c00fc00cc0
noncomputable def c425tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40010c07cccf033f0c0333fcc
noncomputable def c425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16320) c425tll c425tlr
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcf3f33fcff33ccccf330fcc3303c83f200c8f3d03f43fd0cc8333
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425tll_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tll.values = true := by
  decide +kernel
theorem c425tlr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tlr.values = true := by
  decide +kernel
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16320) c425tll c425tlr (by decide +kernel) c425tll_closed c425tlr_closed
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 706369427
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc3d00c80fc0003c0030f0001
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 706369447
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3330f403203f0000f000001
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 709569467
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e30cc0323004c3dc0cb0fc0007c00000300003f3001
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 712769467
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc3d00c8c0ec3f00010003c0003f3001
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 715969467
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e30ccc3d00cb032c3f00010003c0003f3001
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 725569467
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x103f0cfcf3f0c3c0003c0000f3c3c
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0e30cfc32f0f403230c8c0e
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 731969467
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c800e30380010003c0003f0c3d
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 741569467
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03230f80010003c0003f0c3d
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 744769467
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccc3ef0f803230f7c3dc0cb001f3f0001c3f0000f0000fc33f3c01
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 747969467
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3330f8032f0cbc3e30f7cfc00040fc0003c0033f3c3d
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 751169467
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccc3ef0f4032f0fbcfc00040fc0003c0033f0c3d
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 757569467
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03230f80010003c0003f0c3d
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 3266369487
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3d00c8c33c3f00010003c0003f3001
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 4546369487
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303cc3d00cb032c3f00010003c0003f3001
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 16066369487
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcc3330fc03230f7c3dc0cb001f3f0001c3f0000f0000fc33f3c01
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 17346369487
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30cc032f0cbc3330f7cfc00040fc0003c0033f3c3d
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 16066369527
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x40f010cff00ffc0fff000fc0c3f003c000000f00003f0003fc
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc0ff20c0cc30ff3fff400323c0f4f0fd3cff403f2
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 2) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 2) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 709569547
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c3330f40320038001030403c0003c0003f03c1
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 715969547
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce00043c10003c0003f0c3d
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 725569547
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc0007cfcfcf00fc0ff3cc0ff003000003c00fc03c3c
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30f38c333ccc0320cc8cfd30f4f3d3ff40ce
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 731969547
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10ff3ffc00040fc0003c00f0f3cfc
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f38c3333cc33233f4ffd00c80ce
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 744769547
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330f403203f80010003c0003f03c1
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 747969547
noncomputable def c448tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x656759ac62df59d66b00065e359ac62df78d66b1eb7de359ac0008015e2918b780578a40000000040089380001007a4e0000401eb780578a4
noncomputable def c448tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16f5c6b3abd03173aceaf40c58af1abd5bd62bc6af40c5c6b3abd5bd2000ae7400046b3631000000088040000af16110112000ae740004eb3631
noncomputable def c448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110932867500) c448tll c448tlr
noncomputable def c448trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x656755ce62df59d57380065e355ce62df78d5739eb7de355ce0018015d7198b780575c6000800012298b7800048a7ade0001229eb780575c6
noncomputable def c448trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bd20000e0c0c580027de5bd60009f7804480003835bd71acdf580c5ceb37d603162bc5f596f58af17d603171acdf596f5ceb37d6
noncomputable def c448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110932866510) c448trl c448trr
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1577811917501) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaf59d6f1aceb38d662bc40010000), (unpackWindows 9 3 5 0x3d6f62de00316f5818b5bd202240020000), c448t⟩
theorem c448tll_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tll.values = true := by
  decide +kernel
theorem c448tlr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tlr.values = true := by
  decide +kernel
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110932867500) c448tll c448tlr (by decide +kernel) c448tll_closed c448tlr_closed
theorem c448trl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448trl.values = true := by
  decide +kernel
theorem c448trr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448trr.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110932866510) c448trl c448trr (by decide +kernel) c448trl_closed c448trr_closed
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1577811917501) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 760769547
noncomputable def c449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330f403203f80010003c0003f03c1
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  decide +kernel
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 1986369567
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303d000cbf00100004f0010c0f7c03c003f0f00000003c000300f3c0fc
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cffc33cf00f0c0cf3033fc03c03f23cfc8f0f20c3cb30f2fc3cbf3f2
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 8386369567
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f43c3d033f0033c003f00001000f0f0c03f300fc0000000f0003cc000c3c
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33c3c0f0cccc300f0cc3c03f20c0cc00f2000c80c32033c83c33
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 9666369567
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3d000f4303d0000400fc033f003010330000c03c300fc0000000f0003cc00fcc0
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf0cc3c30cf0c03c3c330cccc3c0f00fc800f2033c8003200cf4333d030c83033
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 12226369567
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c00cc00f300003003c000000030003c000fc00
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f4303d030f40301003f00cfc00004003d
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64704) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33000cc3033030cc0cf2000c80c32003c803f2
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c330f0c33c3c0f0003c300f0303c030f
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64704) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 21186369567
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0320fc8c330ff00010003c0003f0c3d
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 22466369567
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3f200c80f230cc0fd0c04c3d03f0000f0003c000043fd
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 16066369587
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff00c8cfd3ff4c3300043fc3ff00fc0003c0033f0c3d
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 709577227
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c80ce00043c10003c000030c3d
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 709577247
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c80ce00043c10003c000030c3d
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 709577267
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c80ce00043c10003c000030c3d
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 709577287
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33033803300c8c3d03f400e0f040010307c000000c00003003d
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 709577327
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c80ce00043c10003c000030c3d
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 709577347
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c80ce00043c10003c000030c3d
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 709577367
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c80ce00043c10003c000030c3d
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 709577387
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33033803300c8c3d03f400e0f040010307c000000c00003003d
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 709577427
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x338c3300c8c3d03f400e0f040010307c000000c0000f003d
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 709577447
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf04c010f040010003c0000f3001
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0cec33803230f40fdc3f7032
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 709577467
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff003c0003000f00303c
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d3f07fc130f43c1c004c01f0073c1
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30323ff7ffd00c83fdc3f4cfdf3f73fd
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33cf38fce30cccce30380cec3383ce
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 709577487
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fd00c80ce00043c10003c0000f0c3d
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 709577547
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c3303f403200380c10f0403c0003c000004c3d
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 712777207
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c3303f403200383c100f40010003c000304c3d
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 715977207
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce0f04c3d0003c0000040fd
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 1999177207
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0320338c330f04c3d0003c0000040fd
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 3279177207
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0320338c330f04c3d0003c0000040fd
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 4559177207
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0320338c330f04c3d0003c0000040fd
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 5839177207
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00ccc3300380fd00c80ce00f40c10f07c000000c000004c3d
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 8399177207
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0320338c330f04c3d0003c0000040fd
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 9679177207
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0320338c330f04c3d0003c0000040fd
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 10959177207
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0320338c330f04c3d0003c0000040fd
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 12239177207
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00ccc3300380fd00c80ce00f40c10f07c000000c000004c3d
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 14799177207
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00ccc3300380fd00c80ce00f40c10f07c000000c000004c3d
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 16079177207
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf070010003c000004c01
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ce30cf03203f70fd00c80ce
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 17359177207
noncomputable def c482tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf070c13307cc100070010000c00f0000c1
noncomputable def c482tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff70fd33f7cfd30f7c3dff0403dc0f40fd
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c482tll c482tlr
noncomputable def c482trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf380cec338cce003b00efff403230c8c0e
noncomputable def c482trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3fff0cc03f00cf03330cf03f
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tll.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tlr.values = true := by
  decide +kernel
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482trl.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482trr.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 18639177207
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0320338c330f04c3d0003c0000040fd
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 22479177207
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00ccc3300380fd00c80ce00f40c10f07c000000c000004c3d
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 23759177207
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc3f03c80ce30ccc3d03f40010003c000f04032
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 725577227
noncomputable def c486tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18bcbb7474022f2000a5b00003b7474022f22dd1d018bc8b7474022f2edd1d017990b744385e64edd10e18b38000100000000004008b380001005e6400010200000b74740
noncomputable def c486tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9476eeb579651dbbadcb16000b674002005bbad5e58016eeb40000b778110000edde044000000220122f3ba3a5b18bcee8e96c0001ba388040458002d9d
noncomputable def c486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1699867535724) c486tll c486tlr
noncomputable def c486trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5e5800016897960b745a20117ba3b7972c5ee8ede5000800016298bc800864922f3ba219258bcbb7783162f22dde0c48bcbb7783122f200219258bcee88649
noncomputable def c486trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x117476f34f2c5d1dbcd3cb160000e0c045805bcd3cb16016f34c00851dba5e5e61476e978008005ba5e00082dd16e80023b745ba5e60016e9780458000383
noncomputable def c486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1620875625890) c486trl c486trr
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600367921201) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1476c02dbb7416e9ba380010000), (unpackWindows 7 3 5 0xc5e48bcaf2ccb16022c0020000), c486t⟩
theorem c486tll_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tll.values = true := by
  decide +kernel
theorem c486tlr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tlr.values = true := by
  decide +kernel
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1699867535724) c486tll c486tlr (by decide +kernel) c486tll_closed c486tlr_closed
theorem c486trl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486trl.values = true := by
  decide +kernel
theorem c486trr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486trr.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1620875625890) c486trl c486trr (by decide +kernel) c486trl_closed c486trr_closed
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600367921201) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 725577247
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa28e000ba940468002ea500002ee644400076d02016ee80001427745005dc9d7376000a9d1bba0bb68482376000a9d08d4800010000000000401474800010000002eda1200000002201
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x46805dddbdb9a017776e8a3800048300240176d9b749005db66011a000120c002000068a00082ed9b09cddf6d0751000801772d48ddf6d0751dd140000e09bb70bb66c2
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1905367161129) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xba2ed80010000), (unpackWindows 10 3 5 0x1cdd91bb6ee8ddbb6e6808ddd15451c0020000), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1905367161129) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 725577267
noncomputable def c488tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x89b8002864826e000a19209bb33262800002cc98e00003332638226e2cc98a209b8b32628000000004008938000100824e000040089bb332628
noncomputable def c488tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x92666a96f048002c9d00080166a953780059aa500002cd5c440003335711826f99321900000002201000199308040448002c9d
noncomputable def c488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591604795492) c488tll c488tlr
noncomputable def c488trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13780b324b20008ccc92c8002000048a4de000012280020b324b2826eccd5504044e64ccdd226e2cd550609b8b35541226eccd5506f04e64ccdd
noncomputable def c488trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc132666f2c0448059bcbbc120166f2c044c999bcb001d266655804480003834dd4016655800700599564dd5266655af048000383
noncomputable def c488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337935996082) c488trl c488trr
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1337959488165) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1266402cb332166599300010000), (unpackWindows 7 3 5 0x104dc89ba6f0bc1202240020000), c488t⟩
theorem c488tll_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tll.values = true := by
  decide +kernel
theorem c488tlr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tlr.values = true := by
  decide +kernel
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591604795492) c488tll c488tlr (by decide +kernel) c488tll_closed c488tlr_closed
theorem c488trl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trl.values = true := by
  decide +kernel
theorem c488trr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trr.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337935996082) c488trl c488trr (by decide +kernel) c488trl_closed c488trr_closed
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1337959488165) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 725577287
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c1000040c013c30403000000330003c000f00c
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f30033bc0330c0cc03320c0f400fd000cbc00e
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 725577327
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x4c0cf033f0cfc03cc00003c000c0000c
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30338c333ccc03230f4f3d03f4332
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 725577347
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1f033f0c0007f000003c000c03cc0
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc333ccc3323cf40fd00c80ce
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 725577367
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf07c0cfc30001fc03cc00003c000c0000c
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30338c333ccc3323cf40fd00c8c0e
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 725577427
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3d0007cfcfff03c1f0f3cc0ff003000003c00fc03f3c
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc0ce0f38f3300c8ffdfff7cfd03f4cfd0ff4332
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 725577447
noncomputable def c494tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8dedeefafc000000088048de8002afc237b883ebf08dec2efafc00002fe2121bda8bf8848000000004014748000100235200004000003ff8848
noncomputable def c494tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25dffdb56f6bfc42ef5bda8bfb9290008017f6d400241ffdb5ed54017f676aa38002fa56f6a00014240000bfb9110000ffee4440468002fa5
noncomputable def c494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 133235201) c494tll c494tlr
noncomputable def c494trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b55000038200080001a28046e20fff5011b0bbffd4046deefff5237b885df548dec2f77d56f6b0bdeef5bdadef7bbd237bfc41f548dedef77d5
noncomputable def c494trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11b77ffb8c0468000483011a017fb8c046c1ffee3002507ff1b80095dffc6e0008ffe1b08009005fc6eed64017f1baaa38000483
noncomputable def c494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 549422786) c494trl c494trr
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1914181876669) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2effc1ff00beffe05fc5ef785ef885ff885eef85df883c0010000), (unpackWindows 7 3 5 0x46f5bda808ded55551c0020000), c494t⟩
theorem c494tll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tll.values = true := by
  decide +kernel
theorem c494tlr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlr.values = true := by
  decide +kernel
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 133235201) c494tll c494tlr (by decide +kernel) c494tll_closed c494tlr_closed
theorem c494trl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trl.values = true := by
  decide +kernel
theorem c494trr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trr.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 549422786) c494trl c494trr (by decide +kernel) c494trl_closed c494trr_closed
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1914181876669) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 725577547
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c130f7ffcfcf3cfc0007cc0ff003000003c00fc03c3c
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30f38c333ccc0320cc83fd03f4cfd3ff40ce
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 2008777207
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf04301cc04f0100070010003000f000c01
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303f0f2033b0ce00cb03230f40fdc3f40f2
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 3288777207
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04f010f073c1c0043010003c000007301
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f033b0ce30cc0f203f70fd00cb0f2
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 4568777207
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04f010f073c1c0043010003c000007301
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0cec338c33c0c80f203f70fd00cb0f2
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 5848777207
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c1c304f010304cc10c070013007c000000c000007301
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc0ccc33033800ec03b0ce03c8032c0c80fdc0f4c3dc3f70f2
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 9688777207
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0338c3303c80fd00c800e00f40c10f040010003c000c04c3d
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 10968777207
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c00e00c80f203383c130f40010003c000c040fd
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 12248777207
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03043c100f40010000c00f000301
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc33003c0ce00c80f20038033
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 14808777207
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00c80f203383c130f40010003c000c040fd
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 16088777207
noncomputable def c504tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c073013c070010003c000007c01
noncomputable def c504tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f4c3dcf04fc1ff07c3d
noncomputable def c504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c504tll c504tlr
noncomputable def c504trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c0c80f2c3cbffd0ff73fd3ff4032
noncomputable def c504trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33ff3ce033b0ce0f38c33
noncomputable def c504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c504trl c504trr
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c504t⟩
theorem c504tll_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tll.values = true := by
  decide +kernel
theorem c504tlr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tlr.values = true := by
  decide +kernel
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c504tll c504tlr (by decide +kernel) c504tll_closed c504tlr_closed
theorem c504trl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504trl.values = true := by
  decide +kernel
theorem c504trr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504trr.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c504trl c504trr (by decide +kernel) c504trl_closed c504trr_closed
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 17368777207
noncomputable def c505tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f3780558a500002ab14a66f48002a9d0008015629553780558a5000000088040000ab15110000000040089380001007a4e00004000448002a9d
noncomputable def c505tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a62ac6ef66f9b2ecbbd02a71bb2ef66f9c6ecbbd02a62ab2ef66f98aacbbd00011bb14a400032f152900011bc54a40a9b2ecbbd
noncomputable def c505tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53396777) c505tlll c505tllr
noncomputable def c505tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7cdf765e335f37d5978cd0015765e335537dd978cd9be71bc6ef400555978cd02a6cbc6ef66f9b2f1bbd02a71bc6ef5537d5978cd
noncomputable def c505tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54de01566c9537800048a7cde000122800500559b254df78de335f37de378cd54df58de335f37d6378cd001578de334002000048a
noncomputable def c505tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432582349) c505tlrl c505tlrr
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678325975997) c505tll c505tlr
noncomputable def c505trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1578de6c800556379b254df58de6c9f37d6379b20015765e6c9537dd979b20015565e6c9537d5979b27cdf565e6c9f37dd979b2
noncomputable def c505trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7cdf765d919f37d5976460015765d919537dd976467cde015591800555976467cdf78de6c8005005564654de0155919537d597646
noncomputable def c505trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1458105973170) c505trll c505trlr
noncomputable def c505trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a62ab1f7e6f4800038302a60009f5e6f980027d754df78dd919f37de3764654df58dd919f37d637646001578dd9180448000383
noncomputable def c505trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9be71bc5f7c0a9b2f17df9be6cbc5f7c0a9c6f17df9be71bb1f7c0a98ab17df02a6cbb1f7e6f9b2ec7df02a71bb1f7e6f98ab17df
noncomputable def c505trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678325954527) c505trrl c505trrr
noncomputable def c505tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432581702) c505trl c505trr
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145202297266) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5e37ac6f765eacb80558de2cbc4558c6ec65d82ab00010000), (unpackWindows 9 3 5 0x4df302a6f9bd537800a9bd202240020000), c505t⟩
theorem c505tlll_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlll.values = true := by
  decide +kernel
theorem c505tllr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tllr.values = true := by
  decide +kernel
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53396777) c505tlll c505tllr (by decide +kernel) c505tlll_closed c505tllr_closed
theorem c505tlrl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlrl.values = true := by
  decide +kernel
theorem c505tlrr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlrr.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432582349) c505tlrl c505tlrr (by decide +kernel) c505tlrl_closed c505tlrr_closed
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678325975997) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505trll_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trll.values = true := by
  decide +kernel
theorem c505trlr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trlr.values = true := by
  decide +kernel
theorem c505trl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1458105973170) c505trll c505trlr (by decide +kernel) c505trll_closed c505trlr_closed
theorem c505trrl_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trrl.values = true := by
  decide +kernel
theorem c505trrr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trrr.values = true := by
  decide +kernel
theorem c505trr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678325954527) c505trrl c505trrr (by decide +kernel) c505trrl_closed c505trrr_closed
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 2) c505tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432581702) c505trl c505trr (by decide +kernel) c505trl_closed c505trr_closed
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145202297266) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 18648777207
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff7cfd03f4cfd0ff43c130f40010003c000c07c3d
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0cc0ce03c83f20f38c3f
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 22488777207
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00c80f203383c130f40010003c000c040fd
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 23768777207
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00c80f203383c130f40010003c000c040fd
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 731977227
noncomputable def c509tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf300ccc333ccc003300c0003000f003c0c
noncomputable def c509tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4fc1ff04c3df0043c1000700130073c1
noncomputable def c509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c509tll c509tlr
noncomputable def c509trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccbffd00cb0320ff73fdc3f4cfdf3f4ffd
noncomputable def c509trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff30f3b3cefcc80cec338c33
noncomputable def c509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c509trl c509trr
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c509t⟩
theorem c509tll_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tll.values = true := by
  decide +kernel
theorem c509tlr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tlr.values = true := by
  decide +kernel
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c509tll c509tlr (by decide +kernel) c509tll_closed c509tlr_closed
theorem c509trl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509trl.values = true := by
  decide +kernel
theorem c509trr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509trr.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c509trl c509trr (by decide +kernel) c509trl_closed c509trr_closed
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 731977247
noncomputable def c510tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf070013307cc1f333fcc0003c00f030001
noncomputable def c510tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70fd33f7cfd30f7c3d3f07fc1c0f40fd
noncomputable def c510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c510tll c510tlr
noncomputable def c510trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b3323ccbf3230cbc323ff7ffd00c8332
noncomputable def c510trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33c3383cecf3bc33
noncomputable def c510tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c510trl c510trr
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c510t⟩
theorem c510tll_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tll.values = true := by
  decide +kernel
theorem c510tlr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tlr.values = true := by
  decide +kernel
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c510tll c510tlr (by decide +kernel) c510tll_closed c510tlr_closed
theorem c510trl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510trl.values = true := by
  decide +kernel
theorem c510trr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510trr.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c510trl c510trr (by decide +kernel) c510trl_closed c510trr_closed
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 731977267
noncomputable def c511tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070010f073c1f333fcc0003c00f030001
noncomputable def c511tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd30f7c3d03f4cfd
noncomputable def c511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c511tll c511tlr
noncomputable def c511trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300eccc8f32fccbc3200cb03230c8332
noncomputable def c511trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc33c3383cecf3bc33
noncomputable def c511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c511trl c511trr
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c511t⟩
theorem c511tll_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tll.values = true := by
  decide +kernel
theorem c511tlr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tlr.values = true := by
  decide +kernel
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c511tll c511tlr (by decide +kernel) c511tll_closed c511tlr_closed
theorem c511trl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511trl.values = true := by
  decide +kernel
theorem c511trr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511trr.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c511trl c511trr (by decide +kernel) c511trl_closed c511trr_closed
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 731977327
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cccf30cc80fd00c80ce0f07c0c000400c0003c003030c3d
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 731977447
noncomputable def c513tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10007001f007cfc0003c00f0f3ffc
noncomputable def c513tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7c3d3f07fc130f40fd
noncomputable def c513tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c513tll c513tlr
noncomputable def c513trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f320ccb3323cc8032cff4ffdfff7032
noncomputable def c513trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fccc33c3383cecf38cf3
noncomputable def c513tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c513trl c513trr
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c513t⟩
theorem c513tll_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tll.values = true := by
  decide +kernel
theorem c513tlr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tlr.values = true := by
  decide +kernel
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c513tll c513tlr (by decide +kernel) c513tll_closed c513tlr_closed
theorem c513trl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513trl.values = true := by
  decide +kernel
theorem c513trr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513trr.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c513trl c513trr (by decide +kernel) c513trl_closed c513trr_closed
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part014
