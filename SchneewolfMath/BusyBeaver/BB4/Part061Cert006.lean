import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c984M : Machine 4 := unpackMachine4 21109445367
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8c320cc8f32333003100000c00330331
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffcc3f00ff03330cc3f
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 21115845367
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c320cc8f32333003100000c00330331
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f330fcc30cfbc03fc0cc3f
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 21119045367
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20cf8c320cc8f32333003100000c00330331
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f030ccc3f00c303fc0fcc3
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 21058245387
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f0c0ff03f30cf32000c03100000cc30cbc03
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 21058261427
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330ff0313034c3203f30fc0003c0030f0031
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 21058341427
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fcc3230f7c3df0c803133f3cfcf0f0000f000c3c03f3c31
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 21058253447
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f30c8c0df037c3230c7cfc00c40fc000300033f3c31
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 21058261447
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3034c32f00c03100000fcc3f3031
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 21058269447
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3034f31fcc433100c7031ccc4cfc03f30fc330000003030c0f303cfc
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ff03f30ffc03f3c8c0300ff0f230c80f2fc3430dcc34f0dc0c8cf2
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 21058293447
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cfcf3f3c3c000003c30f00fc
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330fcc32f0c4c0df037c32
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 1) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 21058333447
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc32f00c0310003c0003f0c3d
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 21058341447
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc32f0f4c32f00c031f0c4cfc00000fcf3f0c3d
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 21058349447
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30cbc32f00c03130f4cfc00000fcf3f3c3d
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 21061445467
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f3038c32f0cbc0e30c7cfc00c40fc000300033f3c31
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 21064645467
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30c8c0ef00c03100000fcc3f3031
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 21071045467
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80310cc4cfc00000c003f3cfc
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc03303bc0ec00fc03
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 21077445467
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0ef00c031000003c03f0c32
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 21083845467
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c833100c8cfc00000c003f0031
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc030038c0ef03bc03
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 21087045467
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff00cc0ef03803f30c80310cc40fc00000c033f0cf2
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 21096645467
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc3ef0c8c3ef00c031f0c4cfc00000fcf3f0c32
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 21099845467
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef00c03130c8cfc00000fcf3f3c32
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 21103045467
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0300c400003f0c32
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 21109445467
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0300c400003f0c32
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 21115845467
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff3ff8cfe0ffbc0330f8c320fc83fc00000fc00c40fe
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 21119045467
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f8cf20cc4c323fc83fc3ff00fc00003c033f0031
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffffef3f8ffef00c0ff
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 21058245487
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00cc3f00c400003f0c32
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 21058245527
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3ffc0333c8ff230fc3313ff003133f00000f000fc0ff0c32
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 21077445547
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80f10fc40fc000003c0cf0031
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cffcc330ffc033038f0e333bf03
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 21109445547
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfe3ffbc0300c43f100000fc0ff0c32
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 21115845547
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcffff00c3fe3ff8c3f0fc83f130c83fc00000fc00c4cfe
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 21058245567
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc0330fccff00c4c3200000fc0ff03f2
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 21058245587
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0f0ff03f30ffc3f00cf32000c03100000fc30c8303
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 22338253227
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30cbc0300c400000300cd
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 22338253247
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30cbc0300c400000300cd
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 22338253287
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc003f00c0cd000000c00c4c32
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 22338253327
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30cbc0300c400000300cd
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 22338253347
noncomputable def c1020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30cbc0300c400000300cd
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  decide +kernel
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 22338253387
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc003f00c0cd000000c00c4c32
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 22338253427
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0334c32f00c0310000c0000f000d
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 22338253447
noncomputable def c1023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f30c8ccdf337c32033703130c703c000003c00c70cd
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1023t⟩
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  decide +kernel
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 22338253467
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30cbc0300c400000f00cd
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 22338253527
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f30c80cd3334cf20cc703c00c4cc000000c000f030d
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 22338253567
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c0cd000003c00c4c32
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 22338253587
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3ff30cc3ffc0fc030c0c0c33cc80cd30c833c000003c00c4003
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 22338261207
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30cbc03003400000c40cd
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 22357469207
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f003bc03033400000c4c32
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 22389469207
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fc03e03c8cf2c0f8ccd0c340cd00c40000300cc00cc4c32
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 22338293207
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffc03fc0fcc30334c32000030000c4f32
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 22338301207
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffcc3f00ff0330fcf323334c320c3400000c43310334cf2
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 22341509207
noncomputable def c1033tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c40c00003000cc030c0
noncomputable def c1033tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd30c80cd3cc7f3103c4ccd
noncomputable def c1033tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1033tll c1033tlr
noncomputable def c1033trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3830e3c3bcf23ccbf3233c8c0e
noncomputable def c1033trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ffc0ccc3f30fc3f
noncomputable def c1033tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1033trl c1033trr
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1033t⟩
theorem c1033tll_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tll.values = true := by
  decide +kernel
theorem c1033tlr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tlr.values = true := by
  decide +kernel
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1033tll c1033tlr (by decide +kernel) c1033tll_closed c1033tlr_closed
theorem c1033trl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033trl.values = true := by
  decide +kernel
theorem c1033trr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033trr.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1033trl c1033trr (by decide +kernel) c1033trl_closed c1033trr_closed
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 22373509207
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc8c323c3400d30340cd00c7f00f303c000000c003c000f1
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3f00fccc3f30cc3f3c0cc03f00cc3e3cc803e3cfbf03
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 22338317207
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f0c0ff03f30cf32000c0cd000003130cbc03
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 22338333227
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f30c8cfdf3f7c32f0c403130c4c0c0003000f0300fd
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 22338333247
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f4c32f00f0310000c0c00c40fd
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 22338333327
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc32f00c031000000c30300fd
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 22338333347
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f4c32f00c0310000c00303003d
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 22338333427
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f4c32f00c0310003c0030f0c3d
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 22338333447
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc32f3f4c32f00fc3103f7c3c0000c3c00c4cfd
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 22338333467
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30cbc32f00c0fd33f7c3c0000c3c00c7cfd
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 22338333487
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30cbc0300c400030f00fd
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 22338333527
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf0f00fc00003c030f0cfc
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc0330ffc3f30c8cf203f4cfd3ff4ff2
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 22338333547
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30cbc0300c400030f00fd
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 22338341207
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc32f3f4c32f00fc3d03f7c31000003130f4cfd
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 22338357207
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00cc3f03f400000c4c32
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 22338373227
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00c433103f40cc00003c000303cc
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc0330c8cf23fc8c3f
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 22338373247
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fd33f403100003c00f30331
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc0330c8cf23fc8c3f
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 22338373327
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc80fd33f4ffd0f3003100003000f00331
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f3cfff3ff30ffc33fcbc03fc0cc3f
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 22338373347
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3ffc0333c8ff230fcffd03f4cfd00c40000f003cc0cc4c32
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 22338373387
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff23ff4c323cc833103f43cc00003c000c4cfd
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f3cfff3ff30ffc3f00c303fc0cc3f
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 22338373427
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc4c3dfff03fc3ff003133f3c3c03f03c00003c0030f3cfc
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcc3f3fcbc03f0ffffd30cbcfd03f4cfd3ff4cf2
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 22338373447
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3ffc0333c8ff230fcffd03f4cfd00c40000f003fc0cc4c32
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 22338373487
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfd0ff403100003c00ff0331
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f33c8ff2f00fc3f
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 22338373527
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3ffc0333c8ff230fcffd03f4cfd00c40000f003fc0cc4c32
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 22338373567
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8cfd0ff4ffd00c433100003c00ff00fd
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f0fc8ff2f00fc3f
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 22338373587
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff23ff4c323cc833103f43fc00003c000c4cfd
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fcf3ffcfc3c3ff0ff03f00c303f30cc3f
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 22338389207
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc0330fccff0ff4c32000003103f43f2
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 22338397207
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3f0f0ff03f30ffc3f00cf32000c0fd000003130c8303
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 23621445327
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f033bc0300c40000030c32
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 23624693207
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f033bc03003400000c4c32
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 23624773207
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb03d0cf733d00c433100000c0330003d
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcc3ff0fcf3ff00ff0333c80ce333bcc3
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 23637445207
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cffc03fc0fcc330c8f32000030000c40ce
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 23640693207
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cffcc3f00ff0330fc0ce3cc8cf20c3400000c433130c8cce
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 23640773207
noncomputable def c1066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8c323cc833100000c000c433d
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cffcc3333bc03fc0cc3f
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1066t⟩
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tl.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 23653445327
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00c031000000c3030c32
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 23653445527
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf0f00fc00003c030f0cfc
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc0330ffc3f03f8cfe30c8cf23fc8ffe
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 23669445227
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf200c433130c80cc00003c000303cc
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc0303f8cfe3ff8c3f
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 23669445267
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8c3233c803100003c00f30331
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc0333f83fe3ff8c3f
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 23669445287
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f8cf20fc8ff200c433100003c00f30c32
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff3ffbc0330fccff
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 23669445327
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff203f8c323cc8cf20f3003100003000f00331
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f3cfff3ff30ffc33ffbc03fc0cc3f
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 23669445347
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3ffc0333f8ffe30fcff230c8cf200c40000f003cc0cc40fe
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 23669445367
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe33f8cf23cc80f23fc833130c83cc00003c000c4332
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3ff0fc33ffcfcfc3ff0ccc3f00ff03f30cc3f
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 23669445387
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe33c8ff203f833130c83cc00003c000c4f32
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f3cfff3ff30ffc3f00c303fc0cc3f
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 23669445467
noncomputable def c1076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3ffc0333f8ffe30fcff230c8cf200c40000f003fc0cc40fe
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1076t⟩
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  decide +kernel
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 23669445487
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe30c8cf23fc803100003c00ff0331
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f0ff8ffef00fc3f
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 23669445527
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3ffc0333f8ffe30fcff230c8cf200c40000f003fc0cc40fe
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 23669445547
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83f130c803100003c00ff0331
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc0303f8cfe3ff8c3f
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 23669445567
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f8cf20fc8ff200c433100003c00ff0c32
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f0ff8ffef00fc3f
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 23669445587
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe33c8ff203f833130c83fc00003c000c4f32
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fcf3ffcfc3c3ff0ff03f00c303f30cc3f
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 23672693207
noncomputable def c1082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfffc330fff033ffbc03f30c0fe30c8f320fc40000c000310f34cfe
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  decide +kernel
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 23672773207
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83fd30c833100003c000c43f1
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc0303f8cfe3ff8c3f
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 735093367
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333c0ccf00d0c0c8000e0c0300031000003000fc000000d
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 760693367
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c34c0df0340313c33f0c03c7c0c0030c0cfc00000f000300f30030c
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf33ccff3330cfc3e3cfbc3300f8c323ccbccd0334ccd00c8c3e
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 767093367
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30c0c8003e3c0cc003100003f0000c030f00d
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 10946293387
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c30333c0cc30323c0340032000cc000d0c0300031fc00000000c000f00000030300d
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 3266293527
noncomputable def c1088tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c0fc300ff00ffc0000c0ff000f30000000f000fc003f300
noncomputable def c1088tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f3c03c0c0f3303c3ff03ffc03cf03f3c003f00003c
noncomputable def c1088tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 960) c1088tlll c1088tllr
noncomputable def c1088tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff0f0fcfc3f033fcff0f000fcf30f03c3ccf0f3c0fc
noncomputable def c1088tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30c7fffc000c7c0310fff33ffcfcff00ffcf3ff0fffc
noncomputable def c1088tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1088tlrl c1088tlrr
noncomputable def c1088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c1088tll c1088tlr
noncomputable def c1088trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c0d3f034f00df30343c0df0034300df0cc40f31f3cc7300d
noncomputable def c1088trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0cbc3cdf3f343032cfc34ff0dccc34f30d0fc37c0cd
noncomputable def c1088trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1088trll c1088trlr
noncomputable def c1088trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cf33f20ffcb3ff20c3cb30f2cf0cb3332cfcc833f2
noncomputable def c1088trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cfc0f3c33cf3cf3cfccfff33ccccff333c3ccf00f
noncomputable def c1088trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c1088trrl c1088trrr
noncomputable def c1088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c1088trl c1088trr
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 5 3 2 0xfcc3f00), c1088t⟩
theorem c1088tlll_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tlll.values = true := by
  decide +kernel
theorem c1088tllr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tllr.values = true := by
  decide +kernel
theorem c1088tll_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 960) c1088tlll c1088tllr (by decide +kernel) c1088tlll_closed c1088tllr_closed
theorem c1088tlrl_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tlrl.values = true := by
  decide +kernel
theorem c1088tlrr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tlrr.values = true := by
  decide +kernel
theorem c1088tlr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1088tlrl c1088tlrr (by decide +kernel) c1088tlrl_closed c1088tlrr_closed
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c1088tll c1088tlr (by decide +kernel) c1088tll_closed c1088tlr_closed
theorem c1088trll_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088trll.values = true := by
  decide +kernel
theorem c1088trlr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088trlr.values = true := by
  decide +kernel
theorem c1088trl_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1088trll c1088trlr (by decide +kernel) c1088trll_closed c1088trlr_closed
theorem c1088trrl_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088trrl.values = true := by
  decide +kernel
theorem c1088trrr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088trrr.values = true := by
  decide +kernel
theorem c1088trr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c1088trrl c1088trrr (by decide +kernel) c1088trrl_closed c1088trrr_closed
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c1088trl c1088trr (by decide +kernel) c1088trl_closed c1088trr_closed
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 16066293527
noncomputable def c1089tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0fff03fcc000f03f3c0fcc03ff0000003f000ff003f0c0
noncomputable def c1089tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3103cc430fc0f3f003fc3ccf0ff3c3c0f03c3c3f0f000fc
noncomputable def c1089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c1089tll c1089tlr
noncomputable def c1089trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cdfff37ff0dfc337fccd3cc37f30dfc034fc0dff034ff0d
noncomputable def c1089trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcff333c3fcfcff3c0ccfc330f0c833f20ffc8f333
noncomputable def c1089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1089trl c1089trr
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1089t⟩
theorem c1089tll_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tll.values = true := by
  decide +kernel
theorem c1089tlr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tlr.values = true := by
  decide +kernel
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c1089tll c1089tlr (by decide +kernel) c1089tll_closed c1089tlr_closed
theorem c1089trl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089trl.values = true := by
  decide +kernel
theorem c1089trr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089trr.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1089trl c1089trr (by decide +kernel) c1089trl_closed c1089trr_closed
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 706293547
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc310ccf3f33c000c4303c00003f00000c03f03c
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf30ccc8f0333c3ccfccd00334f0cd033343032
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 712693567
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0333c034303200338003100003f0000c0f0000d
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 725493567
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc310ccf3f33c000c4303c00003f00000c03f03c
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf33f338f0333c3ccf0ce0c0c83332003380cce
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 735093567
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc7f0c00c0f03c3cff003f30000003f0000300030c0
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccccf0333f0cc03330c0c83c323f034030d3cc3400ce
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 741493567
noncomputable def c1094t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc3032003f8003100003f0000c0f0f00d
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1094t⟩
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094t.values = true := by
  decide +kernel
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 747893567
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c8f00dfc03430323c0f3f03c00003f0000c0f00031
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0333c3fbf0fe3c0cc00fe0c0f8f03efc0f830fe
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 767093567
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff33c0cc03f300ff83032003f80ffe000c433fc0fff0303c00003f0000c3f0f00d
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 725509387
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0cc00330c0cc000e000c830320c038300d000c4000dfc00000000c000f00000030f00d
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 725509547
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd3c37f0d303403103c7c0df0f003c30f3f000003c00f303f3c
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f0ccf0efc3bf33f03800e3038332f334c323cc830e
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 8415109207
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c300e3c0ccf00d00003f000000c43032
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 22495109207
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c0c8300e3c0cc00f100003f000000c4f00d
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 23775109207
noncomputable def c1101tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc303fc003cc03f300fc0003c000000030003c000fc00
noncomputable def c1101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc34fc0d00c34330d0c034f00dfc3000031000343c0d
noncomputable def c1101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61632) c1101tll c1101tlr
noncomputable def c1101trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c0e0f03800ce003c8000e0c0c80c320f0c8300e
noncomputable def c1101trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f3cccc003f0c0fc03333c0cc3c333f0cc3333
noncomputable def c1101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1101trl c1101trr
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1101t⟩
theorem c1101tll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tll.values = true := by
  decide +kernel
theorem c1101tlr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlr.values = true := by
  decide +kernel
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61632) c1101tll c1101tlr (by decide +kernel) c1101tll_closed c1101tlr_closed
theorem c1101trl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trl.values = true := by
  decide +kernel
theorem c1101trr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101trr.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1101trl c1101trr (by decide +kernel) c1101trl_closed c1101trr_closed
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 757509227
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0333c03430320c0f800cc00003f000000300031
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 757509327
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3cc303e3c0cc3032030c4f00d0ccc800cc3c033f00c000300000fc00003000c0300031
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 757509367
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0330c3cc303200cc8303e00330003100003f0003c030f00d
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 757509467
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc30320c0f8003100003f000003f0f00d
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 757509547
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0330cff83ffe0c0f8f00d0c0c830fe00fc40ffc000c400fc00003f00000ff00ff1
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 760709247
noncomputable def c1107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1f33c40031f00c7c0f1fc030f30c00003f0003c033f30c
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccdf333730cd3c337f0cd00337c0cdff3c4f00dfc03430cd
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c1107tll c1107tlr
noncomputable def c1107trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303e3c0f8f332fccc8303e0c0cb3032cf334fccdff3340332
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3ff3ccf0330c3cff0f3cccf8f33e00cfbc33e0ccfbf33e
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1107t⟩
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  decide +kernel
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 760709287
noncomputable def c1108tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c4f0c3033c0cfc33f003303c000000c003c03cc0
noncomputable def c1108tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc334f0d0c3730dfc3700d3037cf1c3c4cf10037c0d
noncomputable def c1108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1108tll c1108tlr
noncomputable def c1108trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0f803e3ccbf32c0fbc320ccb032f33403230cb332
noncomputable def c1108trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33ccff33c3ccc33f0cff3eccf8f3ec0cf333
noncomputable def c1108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1108trl c1108trr
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1108t⟩
theorem c1108tll_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tll.values = true := by
  decide +kernel
theorem c1108tlr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tlr.values = true := by
  decide +kernel
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1108tll c1108tlr (by decide +kernel) c1108tll_closed c1108tlr_closed
theorem c1108trl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108trl.values = true := by
  decide +kernel
theorem c1108trr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108trr.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1108trl c1108trr (by decide +kernel) c1108trl_closed c1108trr_closed
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 760709327
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd3c37f0d303403103c7c0df03000c3033f000003c00f303f0c
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f0ccf3efcfbf33f0f803e30f8332f334c323cc833e
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 760709447
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3334f0cdfc33400cd3c037f00d0c3340cf1fc0c7f0f13ccf00000fc000f03c000c7fcf1
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3cff0330c3cff33e0ccf8f33e3c0cff03e0c0f8f03efc0c8fccdff334303200cc8033e
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 760709487
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccd3c34c0df037f0d00c7c3cfcf3f000003c00f3000f1
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfc333cfbf3efcccc3ef0f8f3230c833200f833e
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 3323909207
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0330c33c03f20c0f800fe30034f00d00003f000000c43032
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 4603909207
noncomputable def c1113tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f03703230cb0310003c0000c4c0d
noncomputable def c1113tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbff200fb3f233cbcf20fc8ff2
noncomputable def c1113tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1113tll c1113tlr
noncomputable def c1113trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff8cfef0f80fec3fbcfe
noncomputable def c1113trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f30cfc33303cccf
noncomputable def c1113tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1113trl c1113trr
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1113t⟩
theorem c1113tll_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tll.values = true := by
  decide +kernel
theorem c1113tlr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tlr.values = true := by
  decide +kernel
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1113tll c1113tlr (by decide +kernel) c1113tll_closed c1113tlr_closed
theorem c1113trl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113trl.values = true := by
  decide +kernel
theorem c1113trr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113trr.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1113trl c1113trr (by decide +kernel) c1113trl_closed c1113trr_closed
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 5883909207
noncomputable def c1114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323037c0d00cb0310037c000000c0000c700d
noncomputable def c1114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30f8ff2ffc803ef3c83f203cb0f233cb3f2
noncomputable def c1114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1114tll c1114tlr
noncomputable def c1114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33fff8033c0cc3fecff8cfe03fb0fef3f8ffe
noncomputable def c1114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfc03cc0ff03cccf
noncomputable def c1114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1114trl c1114trr
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1114t⟩
theorem c1114tll_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tll.values = true := by
  decide +kernel
theorem c1114tlr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tlr.values = true := by
  decide +kernel
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1114tll c1114tlr (by decide +kernel) c1114tll_closed c1114tlr_closed
theorem c1114trl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114trl.values = true := by
  decide +kernel
theorem c1114trr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114trr.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1114trl c1114trr (by decide +kernel) c1114trl_closed c1114trr_closed
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 9723909207
noncomputable def c1115tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c03cc03f3003c300fc0000000f000fc003fc00
noncomputable def c1115tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3200c34330d3cc343c0d00034300d3c034fc0d
noncomputable def c1115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1115tll c1115tlr
noncomputable def c1115trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfe0c0f80c3e0f0f803f2030c83c32003c8003e
noncomputable def c1115trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c300f0f03c33333c0cc3c333f0ccf333
noncomputable def c1115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1115trl c1115trr
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1115t⟩
theorem c1115tll_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tll.values = true := by
  decide +kernel
theorem c1115tlr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tlr.values = true := by
  decide +kernel
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1115tll c1115tlr (by decide +kernel) c1115tll_closed c1115tlr_closed
theorem c1115trl_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trl.values = true := by
  decide +kernel
theorem c1115trr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115trr.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1115trl c1115trr (by decide +kernel) c1115trl_closed c1115trr_closed
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 2) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 12283909207
noncomputable def c1116tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc03fc000cc00f300fc0003c000000030003c000fc00
noncomputable def c1116tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x320f034fc0d3cc34f00d000c4000d0c0340c0d
noncomputable def c1116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258240) c1116tll c1116tlr
noncomputable def c1116trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330f0f800fe000cc003e0f0c800f200fc8303e
noncomputable def c1116trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf0c03c3c0f00c3cf333030cc3c333f0cc000f
noncomputable def c1116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1116trl c1116trr
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1116t⟩
theorem c1116tll_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tll.values = true := by
  decide +kernel
theorem c1116tlr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tlr.values = true := by
  decide +kernel
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258240) c1116tll c1116tlr (by decide +kernel) c1116tll_closed c1116tlr_closed
theorem c1116trl_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116trl.values = true := by
  decide +kernel
theorem c1116trr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116trr.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1116trl c1116trr (by decide +kernel) c1116trl_closed c1116trr_closed
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 16123909207
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc303e003f8f0333c034303200003f000000c403f2
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 17403909207
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fbc3203c83f23037c0d0003c0000c4c32
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffc3330fccff0ff8ffe03f8cfef3fbffe
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 18683909207
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fe0fc803e30fbc0d30c80310003c0030340f2
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc33f3f83fe3ff8c3f
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 17407109207
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc303e3c0ccf00d00003f000000c43032
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 18687109207
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c0f8f0330c0fcf00d00003f000000c43032
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 22527109207
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff003fc03ff0fff830fe0cff8f0330c0c80ff13c034003100003f00000fc4303e
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 8386317367
noncomputable def c1123t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0c03c3033000c830323c0cc00310c037f00000000f00000030f00d
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1123t⟩
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123t.values = true := by
  decide +kernel
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 8386317567
noncomputable def c1124t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0c0c800f23c0cc003100003f000000f0f00d
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1124t⟩
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124t.values = true := by
  decide +kernel
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 10965517207
noncomputable def c1125t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c000e3c0ccf00d00003f000000c43032
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c1125t⟩
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  decide +kernel
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 11000717207
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc0d3c0340c0d003c7f0c0000c4000dfcc03fc000cc03f0000000030000f00030c0
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f3cccc300f3f0ccf033030cc03330f0f8003e0c0f830323cc3400cd0f0c80033
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 21186317247
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37ccc00c433103000cc0000c00f000ccc
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3300fcc3f33c80333037c0d30c8c33
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 21186317447
noncomputable def c1128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fccf2f034c32f0cc331f3f003103f0000f0000c033f0c0d
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1128t⟩
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  decide +kernel
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 21186317567
noncomputable def c1129t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff0c3fc33ff3c0cc03f203fc8303f3c0340ffc000c400fc00003f00000ff03032
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1129t⟩
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 2) c1129t.values = true := by
  decide +kernel
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 22466317207
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00d0303400310c303f0c000037fc000cc03f0000000030000f003f300
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0f0fc0333030ccfc333cccc3c32000cc00cd00c34f30d0c0c8f033
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 2) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 23768717207
noncomputable def c1131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30d03034fc0d00034003100cc4f00dfcc03fc000cc03f0000000030000f003f0c0
noncomputable def c1131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fcfc3f0c0fcfc333ccccf03f3c0cc30ce000cc30f20c0c83c32003380c33
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1131t⟩
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  decide +kernel
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 25026317247
noncomputable def c1132tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc030300c3c030ffc03cf03f3c0fff00f0c0fcc03ff003f00000003c003f000ff003f0c0
noncomputable def c1132tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf30c7c031330c400313ff33ffcc300c7f3cc0cf30f3cc3c330fc0cff03030ccfc3303fcc
noncomputable def c1132tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c1132tlll c1132tllr
noncomputable def c1132tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc34330dccc34fc0d33037cc0dff034f00d0c037300d30037c33133cc7cf31f0037f00d
noncomputable def c1132tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333320f0cb3c320c0c8cfcdf3f37303230f34c0cdf0334ff0d0fc373f0dffc37c3cd
noncomputable def c1132tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c1132tlrl c1132tlrr
noncomputable def c1132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1132tll c1132tlr
noncomputable def c1132trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffccf3f333fccff333cccccf3330fcccfc333c0cff0330c0cf30f2ccfcb3ff2cc0cc3333
noncomputable def c1132trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300fffff3000ff3ff303fcc3ff33ffccf3f30cfcf33f3fc3cc30f3cc3ccf0f300fcff3f3
noncomputable def c1132trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1132trll c1132trlr
noncomputable def c1132trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3ffc0ff0c3fc00ff3f0fffc3f303fc3c3f330ffcc3ffc0fc303fcc0fcf03f030ff3c3f
noncomputable def c1132trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffffcfffcfffff3ffc0fff33ffc3fff3cffc33ffccffcc3fffc3fc03fff0ffff3ff
noncomputable def c1132trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c1132trrl c1132trrr
noncomputable def c1132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c1132trl c1132trr
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3c3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1132t⟩
theorem c1132tlll_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tlll.values = true := by
  decide +kernel
theorem c1132tllr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tllr.values = true := by
  decide +kernel
theorem c1132tll_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c1132tlll c1132tllr (by decide +kernel) c1132tlll_closed c1132tllr_closed
theorem c1132tlrl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tlrl.values = true := by
  decide +kernel
theorem c1132tlrr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tlrr.values = true := by
  decide +kernel
theorem c1132tlr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c1132tlrl c1132tlrr (by decide +kernel) c1132tlrl_closed c1132tlrr_closed
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1132tll c1132tlr (by decide +kernel) c1132tll_closed c1132tlr_closed
theorem c1132trll_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trll.values = true := by
  decide +kernel
theorem c1132trlr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trlr.values = true := by
  decide +kernel
theorem c1132trl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1132trll c1132trlr (by decide +kernel) c1132trll_closed c1132trlr_closed
theorem c1132trrl_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trrl.values = true := by
  decide +kernel
theorem c1132trrr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trrr.values = true := by
  decide +kernel
theorem c1132trr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c1132trrl c1132trrr (by decide +kernel) c1132trrl_closed c1132trrr_closed
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c1132trl c1132trr (by decide +kernel) c1132trl_closed c1132trr_closed
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 25026317447
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf03300fcc303f000c4f00d00003f0000c3f03032
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 706373227
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3330f4031c0c7c3d33300ccc33000c0003c00c033ccc
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 1986373247
noncomputable def c1135tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cc03f303f0c003303ccc0f030030c000003c000fc000f0c0
noncomputable def c1135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03100cc7fccc000c4f031033303ccc0c330f0ccfc330fccc
noncomputable def c1135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261312) c1135tll c1135tlr
noncomputable def c1135trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33dfccf4c33df0cf4333d3c0f7f03dfccc4c03df00f4033d
noncomputable def c1135trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3ff0333c03ff00f0f3cbfcf2fc0c830f2fc3c8f033
noncomputable def c1135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1135trl c1135trr
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1135t⟩
theorem c1135tll_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tll.values = true := by
  decide +kernel
theorem c1135tlr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tlr.values = true := by
  decide +kernel
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261312) c1135tll c1135tlr (by decide +kernel) c1135tll_closed c1135tlr_closed
theorem c1135trl_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trl.values = true := by
  decide +kernel
theorem c1135trr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135trr.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1135trl c1135trr (by decide +kernel) c1135trl_closed c1135trr_closed
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 2) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 4546373247
noncomputable def c1136tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c0f030030c0cc30000c000000f000fc000c0c0
noncomputable def c1136tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330fcc0ff3003cc003300ccc0f33033cc0
noncomputable def c1136tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258240) c1136tlll c1136tllr
noncomputable def c1136tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc03330ccccf3330f0ccf033030cccc333f0cc
noncomputable def c1136tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc733313ccc403313f333fccc000c43331
noncomputable def c1136tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c1136tlrl c1136tlrr
noncomputable def c1136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c1136tll c1136tlr
noncomputable def c1136trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033d3c0f7f03d00cf4303dc00f4c03df00f7303d
noncomputable def c1136trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c8c032f00c8f33df0cf4333dcccf7f33d
noncomputable def c1136trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c1136trll c1136trlr
noncomputable def c1136trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3cbccf20f3cbf0f2f03c830f23c3c8ccf2
noncomputable def c1136trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3f330f3cc3cf00fcc0ccf033cc03ff00f
noncomputable def c1136trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c1136trrl c1136trrr
noncomputable def c1136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1136trl c1136trr
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1136t⟩
theorem c1136tlll_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tlll.values = true := by
  decide +kernel
theorem c1136tllr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tllr.values = true := by
  decide +kernel
theorem c1136tll_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258240) c1136tlll c1136tllr (by decide +kernel) c1136tlll_closed c1136tllr_closed
theorem c1136tlrl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tlrl.values = true := by
  decide +kernel
theorem c1136tlrr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tlrr.values = true := by
  decide +kernel
theorem c1136tlr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c1136tlrl c1136tlrr (by decide +kernel) c1136tlrl_closed c1136tlrr_closed
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c1136tll c1136tlr (by decide +kernel) c1136tll_closed c1136tlr_closed
theorem c1136trll_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136trll.values = true := by
  decide +kernel
theorem c1136trlr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136trlr.values = true := by
  decide +kernel
theorem c1136trl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c1136trll c1136trlr (by decide +kernel) c1136trll_closed c1136trlr_closed
theorem c1136trrl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136trrl.values = true := by
  decide +kernel
theorem c1136trrr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136trrr.values = true := by
  decide +kernel
theorem c1136trr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c1136trrl c1136trrr (by decide +kernel) c1136trrl_closed c1136trrr_closed
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1136trl c1136trr (by decide +kernel) c1136trl_closed c1136trr_closed
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 8386373247
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc031cc3300031cf033300c0f03030cccf3000cc00f30030c000003f000cc300300c
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03cf30fcf3cb30f20f3c8f033cc0c8c33d0c0c8f03d30cc4c03d00cf430f2
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0xfcc3300), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
