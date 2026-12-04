import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c993M : Machine 4 := unpackMachine4 1182693267
noncomputable def c993tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfac81174300000015e0500005d978143eb2015d0c00005d971000000000040005580001005c960000400fac8000408
noncomputable def c993tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5c96000a570055dd976485c97765d92005580576483eb3765d0c00038054d3c000f76534f17258057648
noncomputable def c993tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1077194880048) c993tlll c993tllr
noncomputable def c993tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1725b2ec95c01568bb2571725a2ec95c0156cbb25700558aec95c5c962ba2571725a2e895c5c96cba25717258aec95c
noncomputable def c993tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa2bb2eb4ab90002bad92e4000aeb400022ecb9d000f745d9a000000022810000cb88a040028002bad
noncomputable def c993tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940668520) c993tlrl c993tlrr
noncomputable def c993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590614329692) c993tll c993tlr
noncomputable def c993trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa8f38201f42ba2f9407d22e8be501f4cba2f964b932ecbad92e42bb2eb4002b2ecbad2ae4cbb2eb407d0008be5
noncomputable def c993trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x92e5765d68a4b901175a292e5745d68a4b900005a2000a000162a4b9000058a000b765d62a4b900575a2
noncomputable def c993trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53015426) c993trll c993trlr
noncomputable def c993trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f4000b348ab95d975b292e5765d6c8ab95d175b292e4015d6c8ab901175b292e4045d6ca4b95d175b2
noncomputable def c993trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x17651f0c00832eca5e00000151f0c0080aeca5e01f48bb334807d32eccd20020000a97800822eca5e
noncomputable def c993trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33565887698) c993trrl c993trrr
noncomputable def c993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736855684530) c993trl c993trr
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736866782125) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1765ee8b811700af765002a32ec45d82bb197422e815d000200010000), (unpackWindows 8 3 5 0x1f525c8ab92e4b0156001c0028000), c993t⟩
theorem c993tlll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlll.values = true := by
  decide +kernel
theorem c993tllr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tllr.values = true := by
  decide +kernel
theorem c993tll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1077194880048) c993tlll c993tllr (by decide +kernel) c993tlll_closed c993tllr_closed
theorem c993tlrl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlrl.values = true := by
  decide +kernel
theorem c993tlrr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlrr.values = true := by
  decide +kernel
theorem c993tlr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940668520) c993tlrl c993tlrr (by decide +kernel) c993tlrl_closed c993tlrr_closed
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590614329692) c993tll c993tlr (by decide +kernel) c993tll_closed c993tlr_closed
theorem c993trll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trll.values = true := by
  decide +kernel
theorem c993trlr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trlr.values = true := by
  decide +kernel
theorem c993trl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53015426) c993trll c993trlr (by decide +kernel) c993trll_closed c993trlr_closed
theorem c993trrl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trrl.values = true := by
  decide +kernel
theorem c993trrr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trrr.values = true := by
  decide +kernel
theorem c993trr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33565887698) c993trrl c993trrr (by decide +kernel) c993trrl_closed c993trrr_closed
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736855684530) c993trl c993trr (by decide +kernel) c993trl_closed c993trr_closed
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736866782125) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 1246693267
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc00e00cc0f300c4c3d0003c000330c32
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 110693267
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313333ccc00c40cc0003000f0030cc
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c03ec0f8c32f0c4c3df0f7c32
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 174693267
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc3d30c803ec3300310003c000333031
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 238693267
noncomputable def c997tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0330c03303cc03c03f000000c00f0000c0
noncomputable def c997tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73313333cccfc300ccc330031
noncomputable def c997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c997tll c997tlr
noncomputable def c997trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32ccc8f3dfcf7032f0f433d00f703d30f733d
noncomputable def c997trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f33e300cf0300fb03ec3c8cf2f3c833e
noncomputable def c997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c997trl c997trr
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c997t⟩
theorem c997tll_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tll.values = true := by
  decide +kernel
theorem c997tlr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tlr.values = true := by
  decide +kernel
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c997tll c997tlr (by decide +kernel) c997tll_closed c997tlr_closed
theorem c997trl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997trl.values = true := by
  decide +kernel
theorem c997trr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997trr.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c997trl c997trr (by decide +kernel) c997trl_closed c997trr_closed
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 302693267
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc0330c803e000c031c0c40cc0003c00c330c3d
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 430693267
noncomputable def c999tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0cf03000c3303cc0c033f000303c000000c003c030c0
noncomputable def c999tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f3100c70310cc70cc3333f0ccc30f0c0333ccc
noncomputable def c999tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c999tll c999tlr
noncomputable def c999trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8332fcf4032c0c833dccf4c3d00f703df0f4f3d
noncomputable def c999trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ccc30cfb33e300fcf200fb0f23cc80f233cb03e
noncomputable def c999tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c999trl c999trr
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c999t⟩
theorem c999tll_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tll.values = true := by
  decide +kernel
theorem c999tlr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tlr.values = true := by
  decide +kernel
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c999tll c999tlr (by decide +kernel) c999tll_closed c999tlr_closed
theorem c999trl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999trl.values = true := by
  decide +kernel
theorem c999trr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999trr.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c999trl c999trr (by decide +kernel) c999trl_closed c999trr_closed
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 494693267
noncomputable def c1000tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0330c03303cc03c03f000000c00f0000c0
noncomputable def c1000tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73313333cccfc300ccc330031
noncomputable def c1000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1000tll c1000tlr
noncomputable def c1000trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32ccc8f3dfcf7032f0f433d00f703d30f733d
noncomputable def c1000trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330f33e300cf0300fb03ec3c8cf2f3c833e
noncomputable def c1000tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1000trl c1000trr
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1000t⟩
theorem c1000tll_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tll.values = true := by
  decide +kernel
theorem c1000tlr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tlr.values = true := by
  decide +kernel
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1000tll c1000tlr (by decide +kernel) c1000tll_closed c1000tlr_closed
theorem c1000trl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000trl.values = true := by
  decide +kernel
theorem c1000trr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000trr.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1000trl c1000trr (by decide +kernel) c1000trl_closed c1000trr_closed
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 558693267
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cc3200f80310003c000330c3d
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 750693267
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc3200f80310003c000330c3d
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 814693267
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03ec0f8c3230f7c3df0cb031f330031c330000f0000cc3333c31
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 878693267
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300fb03e30c8c3df0f7c3200c4cccf3300cc0003c00c333031
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 942693267
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0f8c3330c8c3df0f403e00c4cccf3300cc0003c00c333031
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 1070693267
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ccc3200f80310003c000330c3d
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 574693267
noncomputable def c1007tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4c12000ad31304d5555404d9355555013648055540015201555013048055540015355555000038053c3000000155c5000055557144d920000400000000010001520000401304800010000013c54400003d553c30
noncomputable def c1007tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa000aa940000a78a9d0000a9e2a7400000022814c120155561304d55555800018a88a040548a788544c12aaaa151364aaaa8544c122aaa151304aaaab4c4c12000a15136480028544d922aaa150054aa78854
noncomputable def c1007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1306889202508) c1007tll c1007tlr
noncomputable def c1007trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa00012280000a6c3820000a9b0e0ac982aaaaa52a60aaaaa960982aaaaa5826caaaaa9609b0aaaaa582602aaaa96c980aaaaa5000a2aaaa960980002aa5b260000aa9609b0002aa52a602aaaa94002aaaaaa5
noncomputable def c1007trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1554d8eca9855534e20000014d8ec0072aaa9d6001c000a7580070aaa9d62a60014d38ac9855554aa826c01552aa09855554aa826001552aac98000048a826c0001228002cf1548ab26001552aa09b55554aa
noncomputable def c1007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2239825446026) c1007trl c1007trr
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727996967589) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xa9e053c4f15aaaa0156aa9805355542aa80010000), (unpackWindows 9 3 5 0x4136b26104c0a9826c94c1202a40028000), c1007t⟩
theorem c1007tll_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tll.values = true := by
  decide +kernel
theorem c1007tlr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tlr.values = true := by
  decide +kernel
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1306889202508) c1007tll c1007tlr (by decide +kernel) c1007tll_closed c1007tlr_closed
theorem c1007trl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trl.values = true := by
  decide +kernel
theorem c1007trr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trr.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2239825446026) c1007trl c1007trr (by decide +kernel) c1007trl_closed c1007trr_closed
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727996967589) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 638693267
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3000c30300f8c323cc833e30f40cc00c7f000003c00f300f3d
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 1214693267
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f200c4c3d30c8ccc0003c000330fcc
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcf3fec0fb0fe0ff80f3
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 1278693267
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330c803e03cc0310003c000330c3d
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 1281893287
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f4c320330000f000031
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 2561893287
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f4c320330000f000031
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 3905893287
noncomputable def c1013tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cc300cc0f300f00fc03c000000c000c000c0
noncomputable def c1013tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f3100c70310cc70cc3333f0c0c30f0c0333ccc
noncomputable def c1013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1013tll c1013tlr
noncomputable def c1013trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8f32fcf403230c833dccf4c3d00f703df0f4f3d
noncomputable def c1013trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30fc30c00fc03c303cc0c00333cbcf2c00c0c3
noncomputable def c1013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1013trl c1013trr
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1013t⟩
theorem c1013tll_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tll.values = true := by
  decide +kernel
theorem c1013tlr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tlr.values = true := by
  decide +kernel
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1013tll c1013tlr (by decide +kernel) c1013tll_closed c1013tlr_closed
theorem c1013trl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013trl.values = true := by
  decide +kernel
theorem c1013trr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013trr.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1013trl c1013trr (by decide +kernel) c1013trl_closed c1013trr_closed
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 3969893287
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30331c00c40331f033000ccc033000313c03300c0f0300f00000000300000303f00c
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f000ffc3c830f2cc3cbc003000c8303dcc0f4003d3ccc7f331c00f43032
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 4033893287
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30331c00c40331f033000ccc033000313c03300c0f0300f00000000300000303f00c
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000ff000c000fcc3c830320c3cbf0f2000c8303dcc0f4003d3ccc7f331c00f70032
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 2) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 4097893287
noncomputable def c1016tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf030f0c3303cc03033f000303c000000c003c030c0
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3100f4331ccc4f31f33003103330cc3333031
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1016tll c1016tlr
noncomputable def c1016trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3203c803230c8332ccf4f3d30f7c3d0cf7f3d
noncomputable def c1016trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3f0c3003f00f0c0f303f3c8003c00c0c3
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1016t⟩
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tll.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tlr.values = true := by
  decide +kernel
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016trl.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016trr.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 4225893287
noncomputable def c1017tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0330c03303cc03c03f000000c00f0000c0
noncomputable def c1017tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73313333cccfc300ccc330031
noncomputable def c1017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1017tll c1017tlr
noncomputable def c1017trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320cc8f3dfcf4032f0f433d00f703d30f733d
noncomputable def c1017trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30fc00f30303c8cf2f3cb0c3
noncomputable def c1017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1017trl c1017trr
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1017t⟩
theorem c1017tll_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tll.values = true := by
  decide +kernel
theorem c1017tlr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tlr.values = true := by
  decide +kernel
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1017tll c1017tlr (by decide +kernel) c1017tll_closed c1017tlr_closed
theorem c1017trl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017trl.values = true := by
  decide +kernel
theorem c1017trr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017trr.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1017trl c1017trr (by decide +kernel) c1017trl_closed c1017trr_closed
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 4289893287
noncomputable def c1018tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf030f0c3303cc03033f000303c000000c003c030c0
noncomputable def c1018tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33313cc4c31f0c4331f33003103330cc3333031
noncomputable def c1018tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1018tll c1018tlr
noncomputable def c1018trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8332fcf403230c833dccf4c3d00f703df0f4f3d
noncomputable def c1018trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3f0c3003f00ff3cb003fcc80f233cb303
noncomputable def c1018tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1018trl c1018trr
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1018t⟩
theorem c1018tll_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tll.values = true := by
  decide +kernel
theorem c1018tlr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tlr.values = true := by
  decide +kernel
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1018tll c1018tlr (by decide +kernel) c1018tll_closed c1018tlr_closed
theorem c1018trl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018trl.values = true := by
  decide +kernel
theorem c1018trr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018trr.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1018trl c1018trr (by decide +kernel) c1018trl_closed c1018trr_closed
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 4353893287
noncomputable def c1019tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0330c03303cc03c03f000000c00f0000c0
noncomputable def c1019tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc70310cc73313333cccfc300ccc330031
noncomputable def c1019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1019tll c1019tlr
noncomputable def c1019trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320ccbf3d00c8c320cf733dc0f4c3df0f4f3d
noncomputable def c1019trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3f0c3003f00ff3cb003fcc80f233cb303
noncomputable def c1019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1019trl c1019trr
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1019t⟩
theorem c1019tll_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tll.values = true := by
  decide +kernel
theorem c1019tlr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tlr.values = true := by
  decide +kernel
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1019tll c1019tlr (by decide +kernel) c1019tll_closed c1019tlr_closed
theorem c1019trl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019trl.values = true := by
  decide +kernel
theorem c1019trr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019trr.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1019trl c1019trr (by decide +kernel) c1019trl_closed c1019trr_closed
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 4417893287
noncomputable def c1020tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc30c0c3303cc0f033f000303c000000c003c030c0
noncomputable def c1020tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3cc7f3100f70310cc7cccc330ccc00c7331
noncomputable def c1020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1020tll c1020tlr
noncomputable def c1020trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c8f320ccb33203c8032c0c8f3d0cf733dfcf4c32
noncomputable def c1020trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30fc03cc0ff03ff03c30f303300fc033c0c00f
noncomputable def c1020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1020trl c1020trr
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1020t⟩
theorem c1020tll_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tll.values = true := by
  decide +kernel
theorem c1020tlr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tlr.values = true := by
  decide +kernel
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1020tll c1020tlr (by decide +kernel) c1020tll_closed c1020tlr_closed
theorem c1020trl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020trl.values = true := by
  decide +kernel
theorem c1020trr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020trr.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1020trl c1020trr (by decide +kernel) c1020trl_closed c1020trr_closed
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 4545893287
noncomputable def c1021tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0330c03303cc03c03f000000c00f0000c0
noncomputable def c1021tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73313333cccfc300ccc330031
noncomputable def c1021tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1021tll c1021tlr
noncomputable def c1021trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320cc8f3dfcf4032f0f433d00f703d30f733d
noncomputable def c1021trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c00fc03c30fc0cf33303c8cf2f3cb0f3
noncomputable def c1021tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1021trl c1021trr
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1021t⟩
theorem c1021tll_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tll.values = true := by
  decide +kernel
theorem c1021tlr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tlr.values = true := by
  decide +kernel
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1021tll c1021tlr (by decide +kernel) c1021tll_closed c1021tlr_closed
theorem c1021trl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021trl.values = true := by
  decide +kernel
theorem c1021trr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021trr.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1021trl c1021trr (by decide +kernel) c1021trl_closed c1021trr_closed
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 4609893287
noncomputable def c1022tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33300ccf0300f00cfc03000c0c0300f000000003000fc000c0c0
noncomputable def c1022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033130cc70031cc0c403313c333f0ccf033030cccc3300031
noncomputable def c1022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c1022tll c1022tlr
noncomputable def c1022trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03d000c8303dcc0f4f03dfccc4003d0ccc733313ccc7003d
noncomputable def c1022trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003fc0330003f000fcc3c8f0f20c0c8f0320c3cbf0f2
noncomputable def c1022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1022trl c1022trr
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1022t⟩
theorem c1022tll_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tll.values = true := by
  decide +kernel
theorem c1022tlr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tlr.values = true := by
  decide +kernel
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c1022tll c1022tlr (by decide +kernel) c1022tll_closed c1022tlr_closed
theorem c1022trl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trl.values = true := by
  decide +kernel
theorem c1022trr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022trr.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1022trl c1022trr (by decide +kernel) c1022trl_closed c1022trr_closed
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 4673893287
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30331c00c40331f033000ccc033000313c03300c0f0300f00000000300000303f00c
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000ff00cc000fcc3cb30320c3cbf0f2000c8303dcc0f4003d3ccc7f331c00f43032
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 2) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 4737893287
noncomputable def c1024tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc300ccf033cc03030f0cc303f000303c000000c003c00cc0
noncomputable def c1024tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf733d30f403dc0f7c3d3cc4331ccc40313333cccc0c7f31
noncomputable def c1024tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1024tll c1024tlr
noncomputable def c1024trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33f3cb0f233cb0333cc8332cccb032fcf403230c80f2
noncomputable def c1024trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f303fc0fcc3fcf3003f0f33ccff3333cf00f
noncomputable def c1024tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1024trl c1024trr
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1024t⟩
theorem c1024tll_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tll.values = true := by
  decide +kernel
theorem c1024tlr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tlr.values = true := by
  decide +kernel
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1024tll c1024tlr (by decide +kernel) c1024tll_closed c1024tlr_closed
theorem c1024trl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024trl.values = true := by
  decide +kernel
theorem c1024trr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024trr.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1024trl c1024trr (by decide +kernel) c1024trl_closed c1024trr_closed
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 4865893287
noncomputable def c1025tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c5604b5d400090059f585c560035d42565b5d994404560035d40115812d750959600274d00000059914959600034d00558000100000000004035c380001009596000040000035d9944
noncomputable def c1025tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5cac000b2b412b012ecad000a000b2b400000022815eb8000b27412b0002cad95960025da0115812ea645c5604ba9901158002a6400249767d62cb925d9f585c56000a992cbd0059f70
noncomputable def c1025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3073317904216) c1025tll c1025tlr
noncomputable def c1025trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4ac00356e972b000d5ba000a000162a5658b3e8e95eb80000e0812b000058a0000ecfa3240000b3e8c995962cfa324008a5aecad002206bb2b6cb881aecadb2e296bb2b6565bb3e8c9
noncomputable def c1025trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2496bad9ecb925aeb67002406bad9e2ba00096bb0024000ad9ecb901aeb678ae80001a2ecb8a5d95fab2f4000120ecb880595fa5cac04b56e800880595fa002297657eacbd0000e27
noncomputable def c1025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80263435706) c1025trl c1025trr
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1592091929773) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x12ec80594b5c06b8097012d001a00240010000), (unpackWindows 13 3 5 0x2f5cb2f4b95812b5972002565c4008cacb5c5608ac0028000), c1025t⟩
theorem c1025tll_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tll.values = true := by
  decide +kernel
theorem c1025tlr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tlr.values = true := by
  decide +kernel
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3073317904216) c1025tll c1025tlr (by decide +kernel) c1025tll_closed c1025tlr_closed
theorem c1025trl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025trl.values = true := by
  decide +kernel
theorem c1025trr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025trr.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80263435706) c1025trl c1025trr (by decide +kernel) c1025trl_closed c1025trr_closed
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1592091929773) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 4993893287
noncomputable def c1026tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0330c03303cc03c03f000000c00f0000c0
noncomputable def c1026tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc70310cc73313333cccfc300ccc330031
noncomputable def c1026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1026tll c1026tlr
noncomputable def c1026trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323ccbf3d00c8c320cf733dc0f4c3df0f4f3d
noncomputable def c1026trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3f0f3003f00fffcb03333cbcf23fcb333
noncomputable def c1026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1026trl c1026trr
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1026t⟩
theorem c1026tll_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tll.values = true := by
  decide +kernel
theorem c1026tlr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tlr.values = true := by
  decide +kernel
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1026tll c1026tlr (by decide +kernel) c1026tll_closed c1026tlr_closed
theorem c1026trl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026trl.values = true := by
  decide +kernel
theorem c1026trr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026trr.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1026trl c1026trr (by decide +kernel) c1026trl_closed c1026trr_closed
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 5249893287
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc32000c0310003c000330c3d
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 5313893287
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0cc40331c0cc40031c0333c0ccc00c7f00cf0300f00c0030000000c000f000c030000cc
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000ff000c000ffc3c830f2cc3c80003c00cb303d000cb003dfccc4003d0c0f43032
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 5889893287
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c033003cc3230f7c3df0cb031f330031c330000f0000cc3330c31
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 5953893287
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3200cc0310003c000330c3d
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 7681893287
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f4c320330000f000031
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 8961893287
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f4c320330000f000031
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 10369893287
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa312000b27400073222815d1800012256f5805ca64a322000b960055805ca6400000008a05eba0b99d305d180166490aba0b99d3000002e644000000000100624e00004000558000100000001664500088002e58
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1eba0002673a324000ad9caba00026737ade2e657a974600568ca2ade2e657a80090002b67000a2e6562a8c48000382000a0001628055f33a7d100000173315746005ccc55bd7cce9f4400000568ca
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671100077) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xb82e640010000), (unpackWindows 10 3 5 0x1eba15747ade55bd7462deb015746240028000), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671100077) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 10433893287
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ab88a053250002b9d0152016a5700078002d504b52000a57000000022812a64015f0a00000b571000000015e0500548000100000000004024a3800010092920000401a990057c28
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x20000a97ca99000256b6a5a015d38800000547c22a5a015d389a99000050b4c9400012293250000382000a00012280548af86c94c94000ae94000005abbd4b522be1b240028b5748a
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671099813) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5a16ae015c0010000), (unpackWindows 9 3 5 0x35322a64d4b4a96a64a4b5202a40028000), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671099813) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 11073893287
noncomputable def c1035tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f0c00cc0333003cc003c00cf00330000000030003c000fc00
noncomputable def c1035tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0f40c3d000f7c03d0c0f7cccc000c7c0cc3f03000cc033300331
noncomputable def c1035tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c1035tll c1035tlr
noncomputable def c1035trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cb3c32cc0c80c32f30c80032f00c8333d0f0f73c3dcccf43032
noncomputable def c1035trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fc0c3f000f0303f0c0ff30cfc3330c3cb30f2f00cc000f
noncomputable def c1035tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1035trl c1035trr
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248893) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 5 3 2 0xfcc3f00), c1035t⟩
theorem c1035tll_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tll.values = true := by
  decide +kernel
theorem c1035tlr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tlr.values = true := by
  decide +kernel
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c1035tll c1035tlr (by decide +kernel) c1035tll_closed c1035tlr_closed
theorem c1035trl_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035trl.values = true := by
  decide +kernel
theorem c1035trr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035trr.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1035trl c1035trr (by decide +kernel) c1035trl_closed c1035trr_closed
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 2) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248893) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 11137893287
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15aad4000000228100016a88a040028002aa500000155c500068002b4800000000400054800010000002b544000548056854
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa9800025db82d60000e0d305800058b001c000a55d6738000383000a2b5522800000526ba39ce0000e0d6b38000383
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089802) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xac2b540010000), (unpackWindows 9 3 5 0x15304c1705ac054ad6759ce739c0028000), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 2) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089802) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 11649893287
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc32000c0310003c000330c3d
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 11713893287
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0cc40331c0cc40031c0333c0ccc00c7f00cf0300f00c0030000000c000f000c030000cc
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc003fc0030003c0003cc3cbf0f2c000c3032000cb00320c0f7f331000f7003dcc0f430f2
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 12289893287
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c4ccc0003c000333ccc
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fc33003c033f0f4c32f0c8c33
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 12353893287
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3200cc0310003c000330c3d
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 12673893287
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f400cc000c4f00c00000f0000c033f00c
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc033f00cff0f2003c830f23c3c80033
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 2) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 14209893287
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c40331f033000ccc033000313c03300c0f0300f00000000300000303f00c
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff003ffc3c830f2cc3cbc003cc0f7003d0c0f7f331f0cc4f331000f43032
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 14273893287
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30331c00c40331f033000ccc033000313c03300c0f0300f00000000300000303f00c
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff003ffc3c830f2cc3cbc003c00c8303dcc0f4003d3ccc7f331c00f43032
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 14849893287
noncomputable def c1044tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c0cc30300c030303c0c03c003f000000003000cc00000c0
noncomputable def c1044tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0333cc03f303fcc033303ccc0fc3000cc0c33003cc0
noncomputable def c1044tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61632) c1044tlll c1044tllr
noncomputable def c1044tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33030cccc330f0ccc0330c0cc3cc33f30c00333c0cc
noncomputable def c1044tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c7fccc000c700310f3333cccc3330ccccf3330fccc
noncomputable def c1044tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c1044tlrl c1044tlrr
noncomputable def c1044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c1044tll c1044tlr
noncomputable def c1044trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03df00f7f331000f7003d0ccc73331c0cc4c331f0cc4f331
noncomputable def c1044trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf7c33d0ccf7333d00cf7033dcc0f4f03dfc0f4c33d
noncomputable def c1044trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1044trll c1044trlr
noncomputable def c1044trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c83cf2cf3c8fcf2cc3c8f0f20c0c8f0320c3cbf0f2
noncomputable def c1044trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cfc033fc0cfcc33fc00fcc03ff03cfccf3000ffc03f
noncomputable def c1044trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c1044trrl c1044trrr
noncomputable def c1044tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c1044trl c1044trr
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1044t⟩
theorem c1044tlll_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlll.values = true := by
  decide +kernel
theorem c1044tllr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tllr.values = true := by
  decide +kernel
theorem c1044tll_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61632) c1044tlll c1044tllr (by decide +kernel) c1044tlll_closed c1044tllr_closed
theorem c1044tlrl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlrl.values = true := by
  decide +kernel
theorem c1044tlrr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlrr.values = true := by
  decide +kernel
theorem c1044tlr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c1044tlrl c1044tlrr (by decide +kernel) c1044tlrl_closed c1044tlrr_closed
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c1044tll c1044tlr (by decide +kernel) c1044tll_closed c1044tlr_closed
theorem c1044trll_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trll.values = true := by
  decide +kernel
theorem c1044trlr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trlr.values = true := by
  decide +kernel
theorem c1044trl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1044trll c1044trlr (by decide +kernel) c1044trll_closed c1044trlr_closed
theorem c1044trrl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trrl.values = true := by
  decide +kernel
theorem c1044trrr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trrr.values = true := by
  decide +kernel
theorem c1044trr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c1044trrl c1044trrr (by decide +kernel) c1044trrl_closed c1044trrr_closed
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c1044trl c1044trr (by decide +kernel) c1044trl_closed c1044trr_closed
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 14913893287
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30331c00c40331f033000ccc033000313c03300c0f0300f00000000300000303f00c
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff003ffc3c830f2cc3cbc0330c0c8303dcc0f4003d3ccc7f331c00f73032
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 15361893287
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff0c803ff0f4c3130f4c3200c4cccf3300cc0003c00c333031
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 16641893287
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30f4c320330000f000031
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 18049893287
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3d30c8c03c3300310003c000333031
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 18689893287
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc3300fcc3230f7c3df0cb031f330031c330000f0000cc3333c31
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 18753893287
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f30cc03f30c8c3df0f7c3200c4cccf3300cc0003c00c333031
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 19009893287
noncomputable def c1051tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe3003ef13005480fb6404c2e03ef13217c00fbc4c0001b655c50000017b63800000000400054800010000000155c500006d7b638
noncomputable def c1051tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x85e6001f774007000bdcd001c7daf734a980007ddd0000bdb0a040028002aa50152002e1b00549f6b86c00000008a040029f6caa5
noncomputable def c1051tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404836355148) c1051tll c1051tlr
noncomputable def c1051trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbe260002e7f13b800038303a6000162e1798000b9f000bb5ed2c930b8000383c626001f774002800048a000a05ed2caf3b8000383
noncomputable def c1051trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x318c00079ef4c2e001e7be17c00079efbe30001e7bc00700029d72a600002ebca9800fbbaf03a603ed6cc0071f6c9d7
noncomputable def c1051tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3404164238239) c1051trl c1051trr
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3266725314013) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6d7b02f603ecfb61f6b0016001c0010000), (unpackWindows 12 3 5 0xc6317c6217c2617c6277c4e1799530001c02a40028000), c1051t⟩
theorem c1051tll_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tll.values = true := by
  decide +kernel
theorem c1051tlr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tlr.values = true := by
  decide +kernel
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404836355148) c1051tll c1051tlr (by decide +kernel) c1051tll_closed c1051tlr_closed
theorem c1051trl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trl.values = true := by
  decide +kernel
theorem c1051trr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trr.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3404164238239) c1051trl c1051trr (by decide +kernel) c1051trl_closed c1051trr_closed
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3266725314013) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 20609893287
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003100cc7c0cc0033300cc000c7c0c03c03000c000000f000c0303f00c
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff003fcc3cbf0f2f000f303d0c0cbf331f0cc4f3310c0f430f2
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 2) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 20673893287
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30331c00c40331f033000ccc033000313c03300c0f0300f00000000300000303f00c
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff003ffc3c830f2cc3cbc003c00c8303dcc0f4003d3ccc7f331c00f43032
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246577) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246577) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 21249893287
noncomputable def c1054tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcc0cf300fcc0f3303f0c0033003cc0cc303c0c00c303f00000000f00000300f0c0
noncomputable def c1054tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccccf330fcccf3333f0cc033303ccccc333c0cc0c333f30cfc030f30c00330f0cc
noncomputable def c1054tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c1054tll c1054tlr
noncomputable def c1054trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30323ccf7f33d0ccf4033df0cf7333d3c0f4303dcc0f4f331cc0c40331fccc7f03d
noncomputable def c1054trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33fc0cfcc33ff00ff003f300fc033ff33cfc033f03cc3cf20c3cbf0f2ff3c8003f
noncomputable def c1054tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1054trl c1054trr
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1054t⟩
theorem c1054tll_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tll.values = true := by
  decide +kernel
theorem c1054tlr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tlr.values = true := by
  decide +kernel
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c1054tll c1054tlr (by decide +kernel) c1054tll_closed c1054tlr_closed
theorem c1054trl_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054trl.values = true := by
  decide +kernel
theorem c1054trr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054trr.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1054trl c1054trr (by decide +kernel) c1054trl_closed c1054trr_closed
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 21313893287
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc400ccf03300031f0300f00c00000f00000303f00c
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00fff0f2f00cc003f0c0cb3032fccc4303dcc0f430f2
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 21765093287
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c403130c7c310330ccc0003000f003ccc
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f303bc0e00fcc32f3c4c3df0f7c32
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 21768293287
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303803fc3c4c3d30c8031c0c40cc0003c00c3300f1
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 21790693287
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f4c3230380310003c0003300f1
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 21797093287
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f4c3230f80310003c0003300f1
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 21800293287
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf100c7c3103c4ccc0003c000333ccc
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3e00ffc3230f7c3d30c8c3e
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 21803493287
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c403103c4ccc0003c000333ccc
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3e00ffc3230f7c3d30c8c3e
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 21813093287
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f4c3230f80310003c0003300f1
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 21816293287
noncomputable def c1063tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3000313cf300fcc0ff3000cc3c33003c000000f00003f0033cc
noncomputable def c1063tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff4f3fd0c0f400fd3c3f40ff10ffc433f1003c4f0f13cfc4fff1
noncomputable def c1063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1063tll c1063tlr
noncomputable def c1063trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffbf3fe3c3fbf0fe0cff83ff20c0f830320fff4fffd0cfcbf03e
noncomputable def c1063trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fffcfff30fffc3ff03ffcc0fff03fc003f3fffbfffef00fc03ff
noncomputable def c1063tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c1063trl c1063trr
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1063t⟩
theorem c1063tll_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tll.values = true := by
  decide +kernel
theorem c1063tlr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tlr.values = true := by
  decide +kernel
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1063tll c1063tlr (by decide +kernel) c1063tll_closed c1063tlr_closed
theorem c1063trl_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trl.values = true := by
  decide +kernel
theorem c1063trr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063trr.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c1063trl c1063trr (by decide +kernel) c1063trl_closed c1063trr_closed
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 21819493287
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83f233c4ff130f4fcc00c40cc0003c0033300f1
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfffffe00ff03ff3f83fef0f80fe33f8ffe
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 21822693287
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff3ff8c3e33f803f30f40f10fc40cc0003c0000c4c32
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 23169893287
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300300fc0f230f4c32c3cb0cc00c4c0c0003c000333031
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
