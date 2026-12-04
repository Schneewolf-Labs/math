import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c998M : Machine 4 := unpackMachine4 15619175587
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c83c300c400003f0c3d
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 15619183207
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f23ff40f20f0c0fd33f43f1000003130f43fd
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 15619199207
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0c0ff30f400000c40f2
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 16902247247
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0e03383c300c4c31000300000300f2
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 16902247327
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0e03383c300c4c31000300000300f2
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 16902247447
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0e03383c300c4c31000300000f00f2
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 16902247527
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc403c0cf00c00003000cc030c0
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce0f0cc0e0cc4f3103c8f0e
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 16905455207
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcfc30f0f3c303fcc0ec3c8cf2c03400000c703103c8cce
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 16905495207
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffccce33c8c0e0f0c00dc0340310000c00c0c40f2
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 16905535207
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0f40f2c3cb0310000c0000c403d
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfc333383c3cf0c0ff
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 16905575207
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f433dccc70f1cfc4031c0c4cc000000c03f00331
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff3338fce0f0cff230380f2c3f73fd33c8f0e
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 16934271207
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fcc03f003ff30c3cc0f830c300f0c00f2300cb30320c03400003c0000031cc034303e
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 16934279207
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ecc0f800f2c03c8c0f2c00c4300d00000f000000c7300d
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303ff33c3003ff00ffc0f0cc3c3c000cc00300f0c33c3
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 2) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 16934303207
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c8c3e0f0c00d0003c0000c4c0d
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 16934311207
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0f0c03f30f80f200f80c300c800d3037c000000c0000c4c32
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 16934319207
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e0f0c03f3034c320003c0000c40f2
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 16934335207
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e0f0cc3d0003c0000c40f2
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 16934351207
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc3c330fbc3e03ffc3df0c80310003c0030f40f2
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 16934359207
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ecc0f800f2c03cbc0f2c00c4303d00000f000000c7303d
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fcf3c3003ff00ff00f0f03c3c000fc0033c00fc3c3
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 16934399207
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e0f0cc3d0003c0000c40f2
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 16937455207
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0ff33f8c3e03fbcfef037c313034031000300030c40f2
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 16937535207
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c0ff30f8cfef3f8c3df0f40310003c00f0c40f2
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 1987047227
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbccc00c703103330cc000000cc030ccc
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff333cbcf20fcfff3
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 3267055227
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb03103370cd3333ccc000000cc030031
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff333cbcf20fcfff3
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 3267063227
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c800d03370cdf330031000300c3333031
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff333cbcf20fcfff3
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 3267079227
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c80cdc3340f2f330031000300c3333031
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf3fcfff3f3c83f3cfcc00f
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 3267095227
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330c00c330300300000030000c30030300
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c30f200fcc00cd300c40c31330c400f2
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 2) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 3267103227
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c430cc0f3300031c3300c00c000030000c0300c30c
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf033c83cf200fcc00f230cc400cd0333430f2
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 2) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 3267119227
noncomputable def c1026tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc30ccc3303cc0c030f00fc03c000000c000c000c0
noncomputable def c1026tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0df03430dcc3400dc03433100c7031ccc4c0d
noncomputable def c1026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1026tll c1026tlr
noncomputable def c1026trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf3330cfc330ccfcf200cf0f2c3340f233cb033
noncomputable def c1026trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03c3cfcf3c00fc03cff30fcf3f3ffccc0f
noncomputable def c1026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1026trl c1026trr
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1026t⟩
theorem c1026tll_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tll.values = true := by
  decide +kernel
theorem c1026tlr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tlr.values = true := by
  decide +kernel
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1026tll c1026tlr (by decide +kernel) c1026tll_closed c1026tlr_closed
theorem c1026trl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026trl.values = true := by
  decide +kernel
theorem c1026trr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026trr.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1026trl c1026trr (by decide +kernel) c1026trl_closed c1026trr_closed
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 3267159227
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c80fdc3f40f2f330031000300c3333031
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf3fcfff3f3c83f3cfccc0f
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 3267175227
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c430cc0f3300031c0f00c00c00003000000f00cf0c
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf033c83cf200fcc00f233cc400fd033f430f2
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 3267183227
noncomputable def c1029tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x95220536cf1368814db3ca46c002a4d292a000a934b4a8002a4d2d1b000a934952400014a0004b73db1c0013dcf6c7009b000291400000000401369000050800120116c723690000528
noncomputable def c1029tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9525dcf6991369773da644da4dcf6992369014da649524dcf6992369373da6495240536991368f73db3c8da3dcf6cf2368b73db3c9522dcf6cf1368b73db3c9523dcf6cf1369014da64
noncomputable def c1029tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433234557756) c1029tlll c1029tllr
noncomputable def c1029tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x953405372f536d014dcbd00000008a0691b67b9974b46d9ee65d000d014dcbdb4a99ee65d2d1b29b9974a4a99ee65d009b29b9974a4a8a6e65d2d2a29b9974a46ca6e65d009b67b9974
noncomputable def c1029tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb46c0029b2400029b9ee9026c0029b2692a000a6c9b4a80029b2691b000a6c94db5dcf72f400d773dcbd9535dcf72f536d373dcbd0034dcf72f654d373dcbd8db4dcf72f636d773dcbd
noncomputable def c1029tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2434442517693) c1029tlrl c1029tlrr
noncomputable def c1029tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433492441700) c1029tll c1029tlr
noncomputable def c1029trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1dcf4e0a549014d7d200000114e0a91b67b9ee9b46d9ee7ba4000373d382b4a99ee7ba400067b9ee9a4a99ee7ba691b29b9ee9b4a8a6e7ba409b29b9ee9b46ca6e7ba409b67b9ee9
noncomputable def c1029trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9522dcf5f69368b73d7da8da20535f6a548814d7da4da20535f68004b73d7da8da5dcf5f4a549773d7d24da5dcf5f49369373d7d28da40535f4a549373d7d28da4dcf5f48004814d7da
noncomputable def c1029trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1333857146834) c1029trll c1029trlr
noncomputable def c1029trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb46ca6bf51e92a67afd47026ca6bf51e92a29afd47b4a8a6bf51e91b29afd470000a6bf49c00008a748300019e9d20d368f73d7da0013dcf5f6a548f73d7da8da3dcf5f6800067afd27
noncomputable def c1029trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x291b67af8cbb46d9ebe32ed2a67af8cbb46ca6be32e92a67af8cb026d9ebe32ed2a29af8cb026ca6be32ed1b67afd47026d9ebf51e91b67afd47a4a8a6be32e91b29af8cb
noncomputable def c1029trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103759465799) c1029trrl c1029trrr
noncomputable def c1029tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433291114458) c1029trl c1029trr
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828816588521) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x773d6e7b9ee54dc814d001401140010000), (unpackWindows 13 3 5 0x5a36a46c04dad2a52548da49b4a54946d14da32a440048000), c1029t⟩
theorem c1029tlll_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tlll.values = true := by
  decide +kernel
theorem c1029tllr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tllr.values = true := by
  decide +kernel
theorem c1029tll_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433234557756) c1029tlll c1029tllr (by decide +kernel) c1029tlll_closed c1029tllr_closed
theorem c1029tlrl_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tlrl.values = true := by
  decide +kernel
theorem c1029tlrr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tlrr.values = true := by
  decide +kernel
theorem c1029tlr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2434442517693) c1029tlrl c1029tlrr (by decide +kernel) c1029tlrl_closed c1029tlrr_closed
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433492441700) c1029tll c1029tlr (by decide +kernel) c1029tll_closed c1029tlr_closed
theorem c1029trll_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029trll.values = true := by
  decide +kernel
theorem c1029trlr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029trlr.values = true := by
  decide +kernel
theorem c1029trl_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1333857146834) c1029trll c1029trlr (by decide +kernel) c1029trll_closed c1029trlr_closed
theorem c1029trrl_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029trrl.values = true := by
  decide +kernel
theorem c1029trrr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029trrr.values = true := by
  decide +kernel
theorem c1029trr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103759465799) c1029trrl c1029trrr (by decide +kernel) c1029trrl_closed c1029trrr_closed
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433291114458) c1029trl c1029trr (by decide +kernel) c1029trl_closed c1029trr_closed
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828816588521) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 3267191227
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff40fdc3f40313f33fccc0c43cc3333ccc0330000003300cc3333cc
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fff3cfccff30f3fff2cfc8ff2f3c80f2c3c8cf20fc83f3
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 3267199227
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c80fdc3f40f2f330031000300c3333031
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cff3f3c83f3cfcfff3
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 4559847227
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2c3c8cf200c8c31f0c40f200c4cccf33300c00030003033031
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc03fff3003c3cfcfcf0f30fcfccec338cce03ccff3
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 4566247227
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc330c00c330300300000030000c30030300
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c00ce00fcc00f2300c40c31330c430f2
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 2) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 4569447227
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c430cc0f3300031c3300c00c000030000c0300c30c
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf003380cce00fcc0cf230cc400f20c3c83cf2
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 4582247227
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c8c3100c7031f0c7c0c333300c00030003033ccc
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf3fcfff3cf3fcfe0fcf0fef3c80fe33fb3f3
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 4591847227
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2c3c8cf2c0c8c31f0c40f200c4cccf33300c0003000f033031
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff03fff3303c3cfcfcfcf30fcfcfec3f8cfe33ccff3
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 4598247227
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c430cc0f3300031c0f00c00c00003000000f00cf0c
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf003f80cfe00fcc0cf233cc400f20c3c83cf2
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 2) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 4601447227
noncomputable def c1038tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d2205368f2348814da3ca4b0002a4d291a000a934c468002a4d312c000a9348d2400014a0004b6fda1c0013dbf687009a0002914000000004013490000508001201168725890000528
noncomputable def c1038tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d25dbf717234976fdc5c8d24dbf7172589014dc5c4d24dbf717258936fdc5c4d240537172348f6fda3c9623dbf68f2588b6fda3c4d22dbf68f2348b6fda3c4d23dbf68f2349014dc5c
noncomputable def c1038tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2579263445564) c1038tlll c1038tllr
noncomputable def c1038tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa4680029b2711a000a6c900000008a0692c5fb7974c4b17ede5d009a000a6c9a4697ede5d312c29b797402697ede5d311a29b79740268a6de5d291a29b7974a4b0a6de5d311a5fb7974
noncomputable def c1038tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc4b17edfba40000045382c4697edfba409a5fb7ee9a4697edfba692c5fb7ee9c4b0a6dfba711a29b7ee9a4b0a6dfba409a29b7ee9c4b00029b2400029b7ee9a468a6dfba40005fb7ee9
noncomputable def c1038tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2829309748937) c1038tlrl c1038tlrr
noncomputable def c1038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2579521068124) c1038tll c1038tlr
noncomputable def c1038trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9635dbf6ef8004814d7d24d35dbf6efa58d36fdbbe0035dbf6efa34d76fdbbe4d34dbf6efa58d014dbbe0034dbf6ef934d014dbbe0001dbf4e0800d014dbbe8d340536efa34d36fdbbe
noncomputable def c1038trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x96240535f8934936fd7e24d240535f8a348f6fd7d29623dbf5f4a349014d7e20013dbf5f4a348b6fd7d29622dbf5f48004b6fd7d28d220535f4a588814d7d24d22dbf5f49348f6fd7d2
noncomputable def c1038trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325132994514) c1038trll c1038trlr
noncomputable def c1038trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc4b0a6bf51c09a5fafd47c468a6bf51c09a29afd47a468a6bf51e92c29afd470000a6bf49c00008a748300017e9d20e34976fd7e29624dbf5f8934976fd7e29625dbf5f880005fafd27
noncomputable def c1038trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x292c5faf8cbc4b17ebe32e91a5faf8cbc4b0a6be32c09a5faf8cbc4697ebe32e91a29af8cbc468a6be32f12c5fafd47c4697ebf51e92c5fafd470268a6be32e92c29af8cb
noncomputable def c1038trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2824578202951) c1038trrl c1038trrr
noncomputable def c1038tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2424835135458) c1038trl c1038trr
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57660290) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x76fd6dfb7edd4db814d001401140010000), (unpackWindows 13 3 5 0x6258a4b188d291a013496251a493494b118d229a440048000), c1038t⟩
theorem c1038tlll_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tlll.values = true := by
  decide +kernel
theorem c1038tllr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tllr.values = true := by
  decide +kernel
theorem c1038tll_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2579263445564) c1038tlll c1038tllr (by decide +kernel) c1038tlll_closed c1038tllr_closed
theorem c1038tlrl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tlrl.values = true := by
  decide +kernel
theorem c1038tlrr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tlrr.values = true := by
  decide +kernel
theorem c1038tlr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2829309748937) c1038tlrl c1038tlrr (by decide +kernel) c1038tlrl_closed c1038tlrr_closed
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2579521068124) c1038tll c1038tlr (by decide +kernel) c1038tll_closed c1038tlr_closed
theorem c1038trll_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038trll.values = true := by
  decide +kernel
theorem c1038trlr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038trlr.values = true := by
  decide +kernel
theorem c1038trl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325132994514) c1038trll c1038trlr (by decide +kernel) c1038trll_closed c1038trlr_closed
theorem c1038trrl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038trrl.values = true := by
  decide +kernel
theorem c1038trrr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038trrr.values = true := by
  decide +kernel
theorem c1038trr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2824578202951) c1038trrl c1038trrr (by decide +kernel) c1038trrl_closed c1038trrr_closed
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2424835135458) c1038trl c1038trr (by decide +kernel) c1038trl_closed c1038trr_closed
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57660290) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 5827055227
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf2003700d03cbccc00c700c0000c003333031
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 5827063227
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf2003700d03cbccc00c700c0000c003333031
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 5827079227
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf2003700d03cbccc00c700c0000c003333031
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 5827095227
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0003c00cf000cc00f20c3c803f3300c430cc000c4300000003000030030000d
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 5827103227
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0003c00cf000cc00f20c3c803f3300c430cc000c4300000003000030030000d
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 2) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 5827119227
noncomputable def c1044tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7ccc00c700c0000c00f000ccc
noncomputable def c1044tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf2f3c80f2c034c0df0370f2
noncomputable def c1044tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1044tll c1044tlr
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cff03c0cf0f3f00fffcc00fcfccc33f0cc3f33fccc0f
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1044t⟩
theorem c1044tll_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tll.values = true := by
  decide +kernel
theorem c1044tlr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tlr.values = true := by
  decide +kernel
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1044tll c1044tlr (by decide +kernel) c1044tll_closed c1044tlr_closed
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 5827135227
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf200f703d03cbccc00c700c0000c003333031
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 5827151227
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233c8c3200f703d03cbccc00c700c0000c003333031
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 5827159227
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf203cb0f230f403dc0f7c3d00c4cccf333c000000c00c033031
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3c0cfc33f3cfffcf3f33fcfc3300ccc330fcc00f
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 5827183227
noncomputable def c1048tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc330c0ccf033030ccc0030c00c0000300000c003c00c
noncomputable def c1048tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c031000c70031300c4f3ccfc33033ccccf33f3cc
noncomputable def c1048tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c1048tlll c1048tllr
noncomputable def c1048tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f2003cb00f2303c8003dc03c4c0f1f03c7003d
noncomputable def c1048tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f230fcbc3f20cfc803f2cc3c8f0f2fc3cb03f2
noncomputable def c1048tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1048tlrl c1048tlrr
noncomputable def c1048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1048tll c1048tlr
noncomputable def c1048trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcc33f3ccfccf3f3c0fccc3f3fcfc8003300fcfc3f3
noncomputable def c1048trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000f3ffcffff30003c3ff3c3fcccff3f3fcf3ff3
noncomputable def c1048trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1048trll c1048trlr
noncomputable def c1048trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cf30f3fc3cf0cf3c03cfc033cc0cff033f03cf
noncomputable def c1048trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcf0ff3f3fcf3ff3ccfcffcf3c0fcfc3f3fcfcf
noncomputable def c1048trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62415) c1048trrl c1048trrr
noncomputable def c1048tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c1048trl c1048trr
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1048t⟩
theorem c1048tlll_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tlll.values = true := by
  decide +kernel
theorem c1048tllr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tllr.values = true := by
  decide +kernel
theorem c1048tll_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c1048tlll c1048tllr (by decide +kernel) c1048tlll_closed c1048tllr_closed
theorem c1048tlrl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tlrl.values = true := by
  decide +kernel
theorem c1048tlrr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tlrr.values = true := by
  decide +kernel
theorem c1048tlr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1048tlrl c1048tlrr (by decide +kernel) c1048tlrl_closed c1048tlrr_closed
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1048tll c1048tlr (by decide +kernel) c1048tll_closed c1048tlr_closed
theorem c1048trll_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048trll.values = true := by
  decide +kernel
theorem c1048trlr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048trlr.values = true := by
  decide +kernel
theorem c1048trl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1048trll c1048trlr (by decide +kernel) c1048trll_closed c1048trlr_closed
theorem c1048trrl_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048trrl.values = true := by
  decide +kernel
theorem c1048trrr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048trrr.values = true := by
  decide +kernel
theorem c1048trr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62415) c1048trrl c1048trrr (by decide +kernel) c1048trrl_closed c1048trrr_closed
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c1048trl c1048trr (by decide +kernel) c1048trl_closed c1048trr_closed
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 2) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 5827191227
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf200f703d03cbccc00c700c0000c003333031
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3fff3003f3f300cc3f33fcc0cf
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 8387047227
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c30f200fcccc31300c40c31003c830cc30030cc0c03c000000c00030c00c3c000031
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 9667047227
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc430cc0f330c00c000030000c0f00cf0c
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c3cf200fcc30f203cc4cf31003c80cf2
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 10959847227
noncomputable def c1052tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3003c0cf0330000030000c000c0
noncomputable def c1052tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc333f0c033330c3033c0c0c30f0c
noncomputable def c1052tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1052tlll c1052tllr
noncomputable def c1052tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c4fccf3303cccf33fcc
noncomputable def c1052tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb03230cbf310cc73313cc4032
noncomputable def c1052tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1052tlrl c1052tlrr
noncomputable def c1052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1052tll c1052tlr
noncomputable def c1052trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38cf2f3c80f2ccc8f32fccb0f2
noncomputable def c1052trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfcce03cf0ce3c3bf0e0338cce
noncomputable def c1052trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1052trll c1052trlr
noncomputable def c1052trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c00fc03cff3f3cc3f3cfcfff3
noncomputable def c1052trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1052trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13071) c1052trrl c1052trrr
noncomputable def c1052tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1052trl c1052trr
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1052t⟩
theorem c1052tlll_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tlll.values = true := by
  decide +kernel
theorem c1052tllr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tllr.values = true := by
  decide +kernel
theorem c1052tll_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1052tlll c1052tllr (by decide +kernel) c1052tlll_closed c1052tllr_closed
theorem c1052tlrl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tlrl.values = true := by
  decide +kernel
theorem c1052tlrr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tlrr.values = true := by
  decide +kernel
theorem c1052tlr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1052tlrl c1052tlrr (by decide +kernel) c1052tlrl_closed c1052tlrr_closed
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1052tll c1052tlr (by decide +kernel) c1052tll_closed c1052tlr_closed
theorem c1052trll_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052trll.values = true := by
  decide +kernel
theorem c1052trlr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052trlr.values = true := by
  decide +kernel
theorem c1052trl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1052trll c1052trlr (by decide +kernel) c1052trll_closed c1052trlr_closed
theorem c1052trrl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052trrl.values = true := by
  decide +kernel
theorem c1052trrr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052trrr.values = true := by
  decide +kernel
theorem c1052trr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13071) c1052trrl c1052trrr (by decide +kernel) c1052trrl_closed c1052trrr_closed
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1052trl c1052trr (by decide +kernel) c1052trl_closed c1052trr_closed
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 10966247227
noncomputable def c1053tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc0c3c0300c0303000300000030000c30030300
noncomputable def c1053tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30330c33c30cc0cc0f00c3c030030c30c
noncomputable def c1053tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52416) c1053tll c1053tlr
noncomputable def c1053trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4c3310ccc40c310f3300031300c4cc31
noncomputable def c1053trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c0cf300fcc3cf203cc800f20c3c80cce
noncomputable def c1053tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c1053trl c1053trr
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1053t⟩
theorem c1053tll_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tll.values = true := by
  decide +kernel
theorem c1053tlr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tlr.values = true := by
  decide +kernel
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52416) c1053tll c1053tlr (by decide +kernel) c1053tll_closed c1053tlr_closed
theorem c1053trl_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053trl.values = true := by
  decide +kernel
theorem c1053trr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053trr.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c1053trl c1053trr (by decide +kernel) c1053trl_closed c1053trr_closed
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 2) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 10969447227
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccc0fc3030cc0cc30c00c30c30cf0cc0f030cc03330300c000003000030300c3c0
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf033cc03f30f3c830f2033c80cce03cc8cf310fcc4c331300c403310ccc400f2
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 2) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 10982247227
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c0cf300fcc30f203cc800f2033f8c0310c3300031300300000c0000c3c00fc303f31
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 2) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 10998247227
noncomputable def c1056tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc4c0310fc3030cc0f330c3c03003003c0000030000c0f00cf0c
noncomputable def c1056tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f300f3c3cf2033f80cf3003c830f233cc43f3103cc80cf2
noncomputable def c1056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1056tl c1056tr
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1056t⟩
theorem c1056tl_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tl.values = true := by
  decide +kernel
theorem c1056tr_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056tr.values = true := by
  decide +kernel
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 2) c1056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1056tl c1056tr (by decide +kernel) c1056tl_closed c1056tr_closed
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 11001447227
noncomputable def c1057tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8d24fd3d4a291a000a9340013a7ea87234900005288d24a6bd4a00048045a1c0012dc9687009a00029140000000040134900005080269c6e6450004b5faa1c
noncomputable def c1057tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a0400071b92810268fd3f9a256929af57095a4fd3d5c1348bd4da3c4d24fe36d9292b69fc934a469a7aa4d292b35fc9344d2205368f009a29afe68
noncomputable def c1057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2824534403380) c1057tll c1057tlr
noncomputable def c1057trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a7e8e080003f8dca600000114e0800037253820000d7e8e0a92b69ea6c90012d7f1b4692b35ea6c9a4680029b2691a35ea6c9a469a7a9b24004e9fc6d1
noncomputable def c1057trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9a29afd470268a6be32c0003f474830000a6bf49c0003f4fd274d24f535f6800008a74834d220535f49348bd4d7d20012d7e9f4800064a7483
noncomputable def c1057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209325522) c1057trl c1057trr
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41339102921) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x69fc6bf9a7e9afd71b97e9ea6bdfc6bd4d029ba7a9af5000a6e4a01140010000), (unpackWindows 7 3 5 0x1495a91a01344d249a440048000), c1057t⟩
theorem c1057tll_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tll.values = true := by
  decide +kernel
theorem c1057tlr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tlr.values = true := by
  decide +kernel
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2824534403380) c1057tll c1057tlr (by decide +kernel) c1057tll_closed c1057tlr_closed
theorem c1057trl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057trl.values = true := by
  decide +kernel
theorem c1057trr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057trr.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209325522) c1057trl c1057trr (by decide +kernel) c1057trl_closed c1057trr_closed
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41339102921) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 12227055227
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc4cf0c0c3303cccc0f0033c000003000000f00c00c
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c3cf203ccc03f3003c830f203cc4cf3103c340cf2
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 12227063227
noncomputable def c1059tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc0fc000c033003000000c00f000f00
noncomputable def c1059tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33330c033300c3f03fc0003030c
noncomputable def c1059tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 960) c1059tlll c1059tllr
noncomputable def c1059tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031c0c4fccf3303cccf33fcc
noncomputable def c1059tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03700d30373f103c70f10fc400d
noncomputable def c1059tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1059tlrl c1059tlrr
noncomputable def c1059tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1059tll c1059tlr
noncomputable def c1059trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3c80f2cc34f0dfc370f2
noncomputable def c1059trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfc330ccf0333fcbff200ccc33
noncomputable def c1059trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1059trll c1059trlr
noncomputable def c1059trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00fc03cff3fccc3f3cfcfff3
noncomputable def c1059trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3ff0f0c3f30f3c3c3cf
noncomputable def c1059trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c1059trrl c1059trrr
noncomputable def c1059tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c1059trl c1059trr
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1059t⟩
theorem c1059tlll_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tlll.values = true := by
  decide +kernel
theorem c1059tllr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tllr.values = true := by
  decide +kernel
theorem c1059tll_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 960) c1059tlll c1059tllr (by decide +kernel) c1059tlll_closed c1059tllr_closed
theorem c1059tlrl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tlrl.values = true := by
  decide +kernel
theorem c1059tlrr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tlrr.values = true := by
  decide +kernel
theorem c1059tlr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1059tlrl c1059tlrr (by decide +kernel) c1059tlrl_closed c1059tlrr_closed
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1059tll c1059tlr (by decide +kernel) c1059tll_closed c1059tlr_closed
theorem c1059trll_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059trll.values = true := by
  decide +kernel
theorem c1059trlr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059trlr.values = true := by
  decide +kernel
theorem c1059trl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1059trll c1059trlr (by decide +kernel) c1059trll_closed c1059trlr_closed
theorem c1059trrl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059trrl.values = true := by
  decide +kernel
theorem c1059trrr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059trrr.values = true := by
  decide +kernel
theorem c1059trr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c1059trrl c1059trrr (by decide +kernel) c1059trrl_closed c1059trrr_closed
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c1059trl c1059trr (by decide +kernel) c1059trl_closed c1059trr_closed
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 12227079227
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f300f3c30f203c3400f203ccc30cc000c433c000003000030030c031
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 12227095227
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc0cf00c00c330330c00000030000030030f00
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c0f3300fcc00f2300c4cc3103c3430f2
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 12227103227
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3130030cc0c0c3330f00000030000c300033c0
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c0f3300fcc00f2030c4cc3103c3430f2
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 12227119227
noncomputable def c1063tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3300c0c33fc00f00fc00030cc0fc000c00c000003003c003c03cc0
noncomputable def c1063tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0dc034c0dccc70310cc400dff333cc3f33cccc330ccc0f30031
noncomputable def c1063tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1063tll c1063tlr
noncomputable def c1063trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f0cf03330cc333f3cb0f233cbf0dcc34f0d03c8033
noncomputable def c1063trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcffc3f30f3c3c3cff03f00f303fff3cfccff3003c30f
noncomputable def c1063tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1063trl c1063trr
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1063t⟩
theorem c1063tll_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tll.values = true := by
  decide +kernel
theorem c1063tlr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tlr.values = true := by
  decide +kernel
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1063tll c1063tlr (by decide +kernel) c1063tll_closed c1063tlr_closed
theorem c1063trl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063trl.values = true := by
  decide +kernel
theorem c1063trr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063trr.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1063trl c1063trr (by decide +kernel) c1063trl_closed c1063trr_closed
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 12227135227
noncomputable def c1064tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3300c0c33fc00f00fc00030cc0fc000c00c000003003c003c03cc0
noncomputable def c1064tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3dc0f4c3dccc70310cc403dff333cc3f33cccc330ccc0f30031
noncomputable def c1064tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1064tll c1064tlr
noncomputable def c1064trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f0cf03330cc333f3cb0f233cbf3dccf4f3d03c8033
noncomputable def c1064trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcffc3f30f3c3c3cff03f00f303fff3cfccff3003c30f
noncomputable def c1064tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1064trl c1064trr
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1064t⟩
theorem c1064tll_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tll.values = true := by
  decide +kernel
theorem c1064tlr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tlr.values = true := by
  decide +kernel
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1064tll c1064tlr (by decide +kernel) c1064tll_closed c1064tlr_closed
theorem c1064trl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064trl.values = true := by
  decide +kernel
theorem c1064trr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064trr.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1064trl c1064trr (by decide +kernel) c1064trl_closed c1064trr_closed
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 12227151227
noncomputable def c1065tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc0fc000c033003000000c00f000f00
noncomputable def c1065tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33330c033300c3f03fc0003030c
noncomputable def c1065tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 960) c1065tlll c1065tllr
noncomputable def c1065tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333100c70310cc4fccf3303cccf33fcc
noncomputable def c1065tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8f3dfcf433dc0f4c3df0f733d
noncomputable def c1065tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1065tlrl c1065tlrr
noncomputable def c1065tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1065tll c1065tlr
noncomputable def c1065trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c8ff2ffcb0f23ccbf3203c8cf2
noncomputable def c1065trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff330fcf33330cfc330cccf33
noncomputable def c1065trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1065trll c1065trlr
noncomputable def c1065trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c30fcc3cc0fffcc00fc03fc0f
noncomputable def c1065trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1065trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16143) c1065trrl c1065trrr
noncomputable def c1065tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1065trl c1065trr
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1065t⟩
theorem c1065tlll_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tlll.values = true := by
  decide +kernel
theorem c1065tllr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tllr.values = true := by
  decide +kernel
theorem c1065tll_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 960) c1065tlll c1065tllr (by decide +kernel) c1065tlll_closed c1065tllr_closed
theorem c1065tlrl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tlrl.values = true := by
  decide +kernel
theorem c1065tlrr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tlrr.values = true := by
  decide +kernel
theorem c1065tlr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1065tlrl c1065tlrr (by decide +kernel) c1065tlrl_closed c1065tlrr_closed
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1065tll c1065tlr (by decide +kernel) c1065tll_closed c1065tlr_closed
theorem c1065trll_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065trll.values = true := by
  decide +kernel
theorem c1065trlr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065trlr.values = true := by
  decide +kernel
theorem c1065trl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1065trll c1065trlr (by decide +kernel) c1065trll_closed c1065trlr_closed
theorem c1065trrl_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065trrl.values = true := by
  decide +kernel
theorem c1065trrr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065trrr.values = true := by
  decide +kernel
theorem c1065trr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16143) c1065trrl c1065trrr (by decide +kernel) c1065trrl_closed c1065trrr_closed
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1065trl c1065trr (by decide +kernel) c1065trl_closed c1065trr_closed
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 12227159227
noncomputable def c1066tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc00c30003c003f000f0000000300000c003f000
noncomputable def c1066tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0cfcf00c00cf003033c00fc00ff00ffc00f3c0
noncomputable def c1066tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200448) c1066tlll c1066tllr
noncomputable def c1066tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3df00c4cc31f30c400310c330f0ccfc330c031
noncomputable def c1066tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf7fc3d03cf43c3d3c0f7f03d030f4fc3d
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1066tlrl c1066tlrr
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248844) c1066tll c1066tlr
noncomputable def c1066trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f033000cc30333c0ccf0f2ffcf400f20c3cbf0f2
noncomputable def c1066trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccff33ffccc0f330f0ccfc33ff0cc3f33
noncomputable def c1066trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c1066trll c1066trlr
noncomputable def c1066trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc0ffc03c0c0f0f03c300f3cfcff3f30003cf00f
noncomputable def c1066trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3c33cf3cf3fff0f03c3c3f0f3fc3c03cf
noncomputable def c1066trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261135) c1066trrl c1066trrr
noncomputable def c1066tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c1066trl c1066trr
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 6 3 2 0xfcf0fc300), c1066t⟩
theorem c1066tlll_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tlll.values = true := by
  decide +kernel
theorem c1066tllr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tllr.values = true := by
  decide +kernel
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200448) c1066tlll c1066tllr (by decide +kernel) c1066tlll_closed c1066tllr_closed
theorem c1066tlrl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tlrl.values = true := by
  decide +kernel
theorem c1066tlrr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tlrr.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1066tlrl c1066tlrr (by decide +kernel) c1066tlrl_closed c1066tlrr_closed
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248844) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066trll_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trll.values = true := by
  decide +kernel
theorem c1066trlr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trlr.values = true := by
  decide +kernel
theorem c1066trl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c1066trll c1066trlr (by decide +kernel) c1066trll_closed c1066trlr_closed
theorem c1066trrl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trrl.values = true := by
  decide +kernel
theorem c1066trrr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trrr.values = true := by
  decide +kernel
theorem c1066trr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261135) c1066trrl c1066trrr (by decide +kernel) c1066trrl_closed c1066trrr_closed
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c1066trl c1066trr (by decide +kernel) c1066trl_closed c1066trr_closed
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 12227175227
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3303ccc30030c30c33c330cc0c0f0300c00000300000330033c0
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc03cf033c83cf203ccc0f3d003c8c331300c4033133cc430f2
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
