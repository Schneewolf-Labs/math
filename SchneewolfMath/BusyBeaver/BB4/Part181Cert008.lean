import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part181
noncomputable def c1103M : Machine 4 := unpackMachine4 11963637217
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0fc8c3e00c00f133f40fe
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 12283637217
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03f8033003ccfd0fc80f100c0c3003f4c3e
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 12603637217
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83f230f8f3e0fc4cfd00c00f003c4ffd
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0f0ff8ffe00cfc0f
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 14139637217
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc8c3e03f8cfd00c3c3003c7cfd
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 15419637217
noncomputable def c1107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc8c3e03f8cfd00c3c3103c7c32
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1107t⟩
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  decide +kernel
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 16699637217
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc8c3e03f8cfd00c3c3103c7c32
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 18043637217
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8ffd0fc8c3e33c7cf100c303003c4cfd
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff00fc3ff3fcffe33fbcfe0ffbffe
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 18683637217
noncomputable def c1110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3e03fbc3333f7cfd00c3c3003c43f2
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1110t⟩
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  decide +kernel
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 20539637237
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc0fec3fbff2cfc8ff230fbcfdc3c4cfdf330030c030ccc03c43f2
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 20539637297
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc8c3e0ff43f133f4ffd3f30ccc0f303f000c0cf03fc00f1
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03fcffe33f83fec0ff0ff
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 20539637337
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfcc3e3cf80fe03c4cfd00c030c33303f2
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 20539637397
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8cfd3ff43f23f300f100c00f033303f1
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3fcffe03f8cfe0ffbc3f
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 20539637437
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fbc3ff3f43f230fbcfc03c7c3c00c3c3033f0cfd
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 20539637477
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3ff43f230f80f100c0cfc3ff0cfd
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffe33fbcfe0ffbffe
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 20539637497
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3e03f8cfd00c0cfc03c43f2
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 20539637537
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c43f133f43fc00c03f033f0ffc
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3fe30f80fe33f8ffe
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 20539637557
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfd0ff4ffd3ff00f100c0cfc0ff03f1
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffe03f8cfe0ffbc3f
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 20539637577
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3fe30f80fef0fccfd3ff4ffc00c0cfc03c43f2
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 20539637597
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc4cfd3ff4ffc00c03f033f00f1
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcffe03f8cfe0ffbc3f
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 21819637217
noncomputable def c1122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f30f80fe33f403003c43f2
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  decide +kernel
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 23099637217
noncomputable def c1123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe33f83fef0fc3f230f8cfd00c00f13ff40fe
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  decide +kernel
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 24763637217
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf83f230f8cfd00c033003c4ffd
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3ffcffcff
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 25403637217
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe3ff43f230f83f100c03f003c4cfd
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0ff8ffe0fcccff
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 187653397
noncomputable def c1126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0c0ccfe30f80fe0ff8cfd3ff40f100c03cc0fc43f2
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1126t⟩
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  decide +kernel
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 251653397
noncomputable def c1127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f830303c83f230f8c3d33f43cc00c00cc03c4ffd
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1127t⟩
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  decide +kernel
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 507653397
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffd0fcc8fff10c3f433fd030c400f1000c003cc03f30f3f1
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffe03c0c0ffe0fff8fffefc3f8f3fe03fc8303e003fbf3fe
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 827653397
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cfd3ff4cf100c03cc03c4ff1
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefffbcfef0f80fe33f83fe
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 571653597
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f4ffd0cc8cf100c03fc03c4ff1
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffefffbcfef0f80fe33f83fe
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 1339677297
noncomputable def c1131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf30f80fe003ccfd00c00cc03c43f2
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1131t⟩
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  decide +kernel
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 1339677437
noncomputable def c1132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f230f80fe03f00f100c3c3030f0cfd
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1132t⟩
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  decide +kernel
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 5243677217
noncomputable def c1133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c003003c0cf0fc8c3e00c00f133f40fe
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1133t⟩
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  decide +kernel
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 9403677217
noncomputable def c1134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7f3d33f7cfd03c7c3d00c03300cc433d
noncomputable def c1134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0c3333c3cf30f8f3e33c83f23fc80fe
noncomputable def c1134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1134tl c1134tr
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134tl_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tl.values = true := by
  decide +kernel
theorem c1134tr_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134tr.values = true := by
  decide +kernel
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1134tl c1134tr (by decide +kernel) c1134tl_closed c1134tr_closed
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 10043677217
noncomputable def c1135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffdfcf4cfdf3f43f1f0f433100c03f003c433d
noncomputable def c1135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3ff80f3333c0fe33f8c3e0fc8ff23cf83fe
noncomputable def c1135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1135tl c1135tr
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135tl_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tl.values = true := by
  decide +kernel
theorem c1135tr_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135tr.values = true := by
  decide +kernel
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1135tl c1135tr (by decide +kernel) c1135tl_closed c1135tr_closed
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 14139677437
noncomputable def c1136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff03f83f230f83ff33f7cfc03c7c3c00c3c3033f3cfd
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1136t⟩
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  decide +kernel
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 14139677497
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fcc3e03f83fff3f40f133f4cfc00c3c30f3f03f2
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 1) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 18043677217
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03f8ffd0fc8c3e33c7cf100c303003c4cfd
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffffbc03f3f83fe3ffbc3f
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 18683677217
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff30fbcfd0fc80f100c3c3033f40fe
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 1467845257
noncomputable def c1140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f130cb03100c300c00c40f1
noncomputable def c1140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333c0fe3fcbff230fb0fe
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  decide +kernel
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 1531845257
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0c8c320fc80f100c300c00c70f1
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333f0feffc8c3e03f8c03
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 1595845257
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c83f2cfc80f100c300c00c70f1
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333c00330f80fec3fb003
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 1723845257
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c0c40f1c3c7c0c00c300c3030031
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc3fbc03333cc3ecfc8ff2ffc80fe
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 1851845257
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f2ccfc8c3f200fcb03f2f0fc800f1c03c7c00c000c0c00cc00c43032
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf3c00c30cfcc33f00fe303fb303efcfc8303e003fbc0fe
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 2107845257
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4c32f0cbc3100c300c00c40f1
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333c0fe3fcbff230fb0fe
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 2171845257
noncomputable def c1146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c32f0c80f100c300c00c70f1
noncomputable def c1146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333c0fe3fcbff230fb0fe
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  decide +kernel
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 2235845257
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333c0feffc8c3ec3fb3f230c83f203c4030c030031c3c4ff2
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 2555845257
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333c0feffc8c3ec3fb3f230c83f203c4030c030031c3c4ff2
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 1467845277
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f200c8c320fc80f100c300cc0c70f1
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333f0feffc8c3e03f8c03
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 2107845277
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f200cbc320fc80f100c300cf0c70f1
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333f0feffc8c3e03f8c33
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 1467845297
noncomputable def c1151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c4c320fcb03100c300c00c40f1
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333f0feffc8c3e03f8003
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1151t⟩
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tl.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 1723845297
noncomputable def c1152tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf330cc0f3300c00c303000300cc
noncomputable def c1152tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8ff2ffc83f2c3c4cf1f3c73f2
noncomputable def c1152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1152tll c1152tlr
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf003c0cff33fffecff8ffef3f80fec3f8cfe0ff8003
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1152t⟩
theorem c1152tll_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tll.values = true := by
  decide +kernel
theorem c1152tlr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tlr.values = true := by
  decide +kernel
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1152tll c1152tlr (by decide +kernel) c1152tll_closed c1152tlr_closed
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 2107845297
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c7c320fcbc3100c300c30c40f1
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333f0feffc8c3e03f8033
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 2363845297
noncomputable def c1154tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc03330cc0f3000c00c00f0c3c300c
noncomputable def c1154tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfc8ff1c3c43f1cfc7ff1
noncomputable def c1154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1154tll c1154tlr
noncomputable def c1154trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff83fecff8cfe30f80fec3fbcfe
noncomputable def c1154trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf00cc00f033fccf
noncomputable def c1154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1154trl c1154trr
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1154t⟩
theorem c1154tll_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tll.values = true := by
  decide +kernel
theorem c1154tlr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tlr.values = true := by
  decide +kernel
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1154tll c1154tlr (by decide +kernel) c1154tll_closed c1154tlr_closed
theorem c1154trl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154trl.values = true := by
  decide +kernel
theorem c1154trr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154trr.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1154trl c1154trr (by decide +kernel) c1154trl_closed c1154trr_closed
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 1339901337
noncomputable def c1155tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3fc0c00cf33c03f30f03c3c3f00ccc03c30f0cc03030000c3c030f30c3cf30
noncomputable def c1155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3340ccd3cfc4f0f13f3c4fff100cc4c3cc33f30c0cc30c30cf0c3333000f1
noncomputable def c1155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52236) c1155tll c1155tlr
noncomputable def c1155trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fbfcfe3c3fbff3e003fbf0feff0fbf03e0f0f80ff20f3c803f20c0fbf33e
noncomputable def c1155trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0c33cf30f3fc3c3ccf3c03cfffeffff80ffe3cffbf3fe0fff8fc0f
noncomputable def c1155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1155trl c1155trr
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1155t⟩
theorem c1155tll_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tll.values = true := by
  decide +kernel
theorem c1155tlr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tlr.values = true := by
  decide +kernel
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52236) c1155tll c1155tlr (by decide +kernel) c1155tll_closed c1155tlr_closed
theorem c1155trl_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155trl.values = true := by
  decide +kernel
theorem c1155trr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155trr.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1155trl c1155trr (by decide +kernel) c1155trl_closed c1155trr_closed
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 1467845357
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c70f130c8c3100c300cc0c7c31
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc3fbc03333cc3ecfc8ff2ffc80fe
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 2107845357
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33333c3f230f80fef0c40f100c300c30c7c32
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 1467845377
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c32f0c80f100c300cc0c70f1
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333c0fe3fcbff230fb0fe
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 2107845377
noncomputable def c1159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33333c3f230f80fe03c4c3200c300cf0c7c32
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1159t⟩
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  decide +kernel
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 1467845397
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc8c320fc80f100c300cc0c70f1
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333f0feffc8c3e03f8c03
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 1723845397
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c0fe000cc0303c43f200c000cc030c3e
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 2107845397
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33333cc3e03f8c3303c7c3200c300cf0c43f2
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 2363845397
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb3cc03c43f1cc300cc00c00f0c0330cc
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3333cccccf0ff8ffe3cf80fe33f8c33
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 1467845457
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4c32f0c8c3100c303cc0c40f1
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333c0fe3fcbff230fb0fe
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 1531845457
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cbc320fc80f100c303c30c70f1
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333f0feffc8c3e03f8c03
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 1595845457
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f0c83f2cfc80f100c303c30c70f1
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333c00330f80fec3fb003
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 1723845457
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0c40f1c3c7c3c00c303c30f0c31
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc3fbc03333cc3ecfc8ff2ffc80fe
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 2107845457
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f1f0cbc3100c303c30c40f1
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333c0fe3fcbff230fb0fe
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 2171845457
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333c0feffc8c3ec3fb3f2f0c83f203c4030c0f0c31c3c4ff2
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 2235845457
noncomputable def c1170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333c0feffc8c3ec3fb3f2f0c83f203c4030c0f0c31c3c4ff2
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1170t⟩
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  decide +kernel
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 2555845457
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333c0feffc8c3ec3fb3f2f0c83f203c4030c0f0c31c3c4ff2
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 1467845477
noncomputable def c1172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc03333c0feffc8c3ec3fb3f230c83f203c4030c0f3031c3c4ff2
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1172t⟩
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  decide +kernel
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 2107845477
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c32f0c80f100c303cf0c70f1
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333c0fe3fcbff230fb0fe
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 1467845497
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc8c320fc80f100c303cc0c70f1
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333f0feffc8c3e03f8c03
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 2107845497
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbc320fc80f100c303cf0c70f1
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333f0feffc8c3e03f8c33
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 1723845597
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3333c0fe30f8f3e030f33c03c703c00c03300cf03f2
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 2363845597
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2cff00f10fc70fc00c03f0c0f03fc
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0fccff3333cffe03f8cfe0ff8cf3
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 2619853217
noncomputable def c1178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0feffc8c3ec3f83f2cfcb0f100c00f1c034ff2
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1178t⟩
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  decide +kernel
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 2683861217
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc8c320fc83cd03370cdcf3400d33c7cf103c4030c0c0031c3c700d
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc033ffbffe333c3fe33fbcfe03fbff230fbc3ec3fb3fe
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 3323861217
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c034ccdf3340f100c3c3000c70f1
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc3fbc33333cc3ecfc8ff2ffc80fe
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 2683869217
noncomputable def c1181tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd33c7cf1c0340f100c3030c0c70f1
noncomputable def c1181tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcb0f200c8c3203c83f2
noncomputable def c1181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1181tll c1181tlr
noncomputable def c1181trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffbcfe0ffb0fe30fbc3e03f8cfe
noncomputable def c1181trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3cc0ffff8c03f00cccf
noncomputable def c1181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1181trl c1181trr
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1181t⟩
theorem c1181tll_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tll.values = true := by
  decide +kernel
theorem c1181tlr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tlr.values = true := by
  decide +kernel
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1181tll c1181tlr (by decide +kernel) c1181tll_closed c1181tlr_closed
theorem c1181trl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181trl.values = true := by
  decide +kernel
theorem c1181trr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181trr.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1181trl c1181trr (by decide +kernel) c1181trl_closed c1181trr_closed
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 3323869217
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f33403230cb0f1c03703100c3c3003c4ccd
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33f03cc3e03fbff2cfc8ff2c0fb0fe
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 2683877217
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc3f8c3e03f80033fc83f2cfcb0f100c00f1c037ff2
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 3323877217
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf334c3203370cd33340f1c3c7c3000c0c3000c700d
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff0cc00fc03c0fec3fbff2cfc8ff230f8033
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 2619893217
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8ccf0fc8c3e3cfb00dcc3433000c0c3003c40cd
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 2683901217
noncomputable def c1186tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c4c3100c3030c0c7c31
noncomputable def c1186tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbc32f3cb3cdf3c700dc334c32
noncomputable def c1186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1186tll c1186tlr
noncomputable def c1186trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec3f8cfef3fbc3e3fcbff230f80fe
noncomputable def c1186trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3ffbffef00cccf
noncomputable def c1186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1186trl c1186trr
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1186t⟩
theorem c1186tll_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tll.values = true := by
  decide +kernel
theorem c1186tlr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tlr.values = true := by
  decide +kernel
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1186tll c1186tlr (by decide +kernel) c1186tll_closed c1186tlr_closed
theorem c1186trl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186trl.values = true := by
  decide +kernel
theorem c1186trr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186trr.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1186trl c1186trr (by decide +kernel) c1186trl_closed c1186trr_closed
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 3323901217
noncomputable def c1187tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb3ac6318f02cebc8c63c0b3a80038f02cea01c63c0b3a8e318f02cea38f2360b3ac63c8d800000000603f3480001802cea01f2360b3af23c8d8
noncomputable def c1187tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28e3cb4d000b18f2d34ff98003e2501f400030b407f807cb4d00016658a0400047966152ceb1e463c000000032810001cb30a0400072ccb1d
noncomputable def c1187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771634043120) c1187tll c1187tlr
noncomputable def c1187trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800058e0000002de580038018fe9000e3e599f4000016f3820167c8c79540598f91e55016601c79540598e31e55016718c7954059c791e55
noncomputable def c1187trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x59c63cadb0167c8f2b6c003800bd3f016601f2b6c0598e3cadb3fe6000120c0598f96ab3000b1e5a6c8002f2cc9da01fe0002788059c796ab3
noncomputable def c1187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 687434162) c1187trl c1187trr
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 790874957) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xe47918f071e007c8f2c3e5a3c88f91e46318c47188071e598002c0018000), (unpackWindows 6 3 5 0x7f9ff30166001c0028000), c1187t⟩
theorem c1187tll_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tll.values = true := by
  decide +kernel
theorem c1187tlr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tlr.values = true := by
  decide +kernel
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771634043120) c1187tll c1187tlr (by decide +kernel) c1187tll_closed c1187tlr_closed
theorem c1187trl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trl.values = true := by
  decide +kernel
theorem c1187trr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trr.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 687434162) c1187trl c1187trr (by decide +kernel) c1187trl_closed c1187trr_closed
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 790874957) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 3323909217
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cd3ff34cf0d30034c30d3c337f3f0fffc3f0f0000c3f030ff3c000f1
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c3ccf3c0ccf3333fccc3f3e003f8303e0f0c803f20ccf80cfe
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 2683917217
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd0fc8ff1c0370cdcfc00f100c3030c3c0cf1
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fffe300cf03f3f83fef0f80fe33f8ffe
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 3323917217
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cc3e03f8c33c034ccd00c3c3003c43f2
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 2619933237
noncomputable def c1191tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccc30300ccc33000c00c303030c300c
noncomputable def c1191tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdf3c703d03f70f1cf30fcc03c4cf1
noncomputable def c1191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1191tll c1191tlr
noncomputable def c1191trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f80fec3fbff20fcb3f23fc8c3e
noncomputable def c1191trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fffe0ffb3fe3ff8ccf
noncomputable def c1191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1191trl c1191trr
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1191t⟩
theorem c1191tll_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tll.values = true := by
  decide +kernel
theorem c1191tlr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tlr.values = true := by
  decide +kernel
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1191tll c1191tlr (by decide +kernel) c1191tll_closed c1191tlr_closed
theorem c1191trl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191trl.values = true := by
  decide +kernel
theorem c1191trr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191trr.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1191trl c1191trr (by decide +kernel) c1191trl_closed c1191trr_closed
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 2619933337
noncomputable def c1192tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03030c003300c3030f3033c0c3000c3030f0c0ff0
noncomputable def c1192tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d03f4cf1f3c703d3f300f13c33f0c33330f1
noncomputable def c1192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1192tll c1192tlr
noncomputable def c1192trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfbf3effc8c3ef0f83f2cfc83fd33f7cfdcff4ff2
noncomputable def c1192trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fffe333fccf0ffb3fec3f8cfef3f8ffe
noncomputable def c1192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1192trl c1192trr
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1192t⟩
theorem c1192tll_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tll.values = true := by
  decide +kernel
theorem c1192tlr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tlr.values = true := by
  decide +kernel
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1192tll c1192tlr (by decide +kernel) c1192tll_closed c1192tlr_closed
theorem c1192trl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192trl.values = true := by
  decide +kernel
theorem c1192trr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192trr.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1192trl c1192trr (by decide +kernel) c1192trl_closed c1192trr_closed
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 2619933357
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40f100c0c3030330f1
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0fe333cc3ecfc8ff2ffc80fe
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 2619933437
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fd30f3c3c00c0c30f0c00f1
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0fec3f8ccf3fcbff2f3f43f2cfc8c3e
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 2619933537
noncomputable def c1195tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f0c3c03f30fccfc0ff000c0c300fc3ff0
noncomputable def c1195tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f73f13fc7ff103c70f1cff0ffcfff03f1
noncomputable def c1195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1195tll c1195tlr
noncomputable def c1195trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e03fb3f23fcbff23ff7ffdc3f43fdcff43f2
noncomputable def c1195trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcff8ffe33fbcfe0ffbffe
noncomputable def c1195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1195trl c1195trr
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1195t⟩
theorem c1195tll_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tll.values = true := by
  decide +kernel
theorem c1195tlr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tlr.values = true := by
  decide +kernel
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1195tll c1195tlr (by decide +kernel) c1195tll_closed c1195tlr_closed
theorem c1195trl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195trl.values = true := by
  decide +kernel
theorem c1195trr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195trr.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1195trl c1195trr (by decide +kernel) c1195trl_closed c1195trr_closed
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 2619933557
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f40f100c0c3030f30f1
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0fe333cc3ecfc8ff2ffc80fe
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 2619933577
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f40f100c0c3030f30f1
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0fe333cc3ecfc8ff2ffc80fe
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 2619933597
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb03d03f70fd03c70f100c0c3030f003d
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c0fe3fcbff230fb0fe
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 2683941217
noncomputable def c1199tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dc3c4cf1f3c7c3100c303030c40f1
noncomputable def c1199tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ffdfff7cfdf0f70fd33f73fd
noncomputable def c1199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1199tll c1199tlr
noncomputable def c1199trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe03fb0fe33f8c3ecfc8ff2ffcbc3e
noncomputable def c1199trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc03cff8ffefff8ccf
noncomputable def c1199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1199trl c1199trr
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1199t⟩
theorem c1199tll_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tll.values = true := by
  decide +kernel
theorem c1199tlr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tlr.values = true := by
  decide +kernel
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1199tll c1199tlr (by decide +kernel) c1199tll_closed c1199tlr_closed
theorem c1199trl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199trl.values = true := by
  decide +kernel
theorem c1199trr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199trr.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1199trl c1199trr (by decide +kernel) c1199trl_closed c1199trr_closed
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 3323941217
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f703df0f4cfdf0c40f100c3c3030c70f1
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f0fef0ccccfffc8c3e0fcb3f23fc80fe
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 2683949217
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fcb3fd30cb3f2c0f4cf1f3c40f100c3030c3c70fd
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffef00fccfcffbcfe0ffb0fef0f80fe33f8ffe
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 3323949217
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fcb3fd30cb3f233f703dc3f40f100c3c30c3c7cfd
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffef0cfccfcffbcfe0ffb0fef0f80fe33f8ffe
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 2683957217
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f8ff2ffc83f2cff4c32cfcb03d33c7cf103c4030c0c3031c3c70fd
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf303cc03f00cccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 3323957217
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f4c3203c70f100c3c30c0c703d
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33f03cccf03fb0fe3fcbff230f8c33
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 2619973217
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc703dc3f4ff000c0cf00fc00f1
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cffe333ccfe0fc8c3e03f83fe
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 2619981217
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ec3f73fd0fc8ff100c00f133c703d
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fffe333c3fe03f8cfef3f8ffe
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 2683989217
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8cf2cff4c32f3cb03d33c7cf103c4030c0c3031c3c70fd
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0ffffbc03333f3fef3f83fec3f8c3ef0f80fe33f8ffe
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 3323989217
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2f3c83f230cbcfdcff4cf2c3f70f1c0f703100c3c3003c4cfd
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc33f03fccf3ff83fecff80feffc8c3ec3fbffe
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 3963845217
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3effcb03ecfcbcf20fc8ff2c0c8cf1f3c40f100c3030c3c4cf2
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cc03f03fccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 4027845217
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf2f3c83f2c3c703200c303103c4c32
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc03f03cccf03fb0feffcb03e30f8c03
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 4283845297
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0f8ff2ffc83f233cbcf2cfcbcf1c3c4cf1c030030c0c000c03c7032
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f000cc03333cffe0ffb3fe33fbc3e03fb0fef3fbffe
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 4283845397
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2000cbc0320c3c8300c000c0000cf003000f1
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf3c00c000f3c03c30030c0f800fe0000f3003
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 4283845557
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303e3fcbff20fc8cf2f3cb3f2f3c70f133c703c00c003c03c7032
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fffe300cccfcffbcfe0ffb0fef0f80fe33f8ffe
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 4283845597
noncomputable def c1214tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c0320ccf3333c003c4033c30cf0c03c000c00330f00f3c33c
noncomputable def c1214tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f2300fbccf20f3cb3cf2cc3c80cf2303cbc0f20c3c8ccf2
noncomputable def c1214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1214tll c1214tlr
noncomputable def c1214trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c3cc30c30f30c33c30c00fe033f8c33e00cfb033e0ccfb3003
noncomputable def c1214trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cccf0f33c30cf0333ccccf0cc3f330f3f30f300f3c03cf30f
noncomputable def c1214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212163) c1214trl c1214trr
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c1214t⟩
theorem c1214tll_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tll.values = true := by
  decide +kernel
theorem c1214tlr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tlr.values = true := by
  decide +kernel
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1214tll c1214tlr (by decide +kernel) c1214tll_closed c1214tlr_closed
theorem c1214trl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trl.values = true := by
  decide +kernel
theorem c1214trr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214trr.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212163) c1214trl c1214trr (by decide +kernel) c1214trl_closed c1214trr_closed
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 4603861217
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f33703230cb0f1c03403100c3c3003c4ccd
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33f03cc3e03fbff2cfc8ff2c0fb0fe
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 4603869217
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb03233cbcf2c3c4ccd00c3c3003c7ccd
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f03cccf30f80fe3fcbff2c0fb0fe
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 4603877217
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fc8032c0c8cf2c3c4ccd00c3c3003c7ccd
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33c03fc0f30f80fe3fcbff2c0fb0fe
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 4603909217
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf20f3cb3cf2cc3cbc0f20c3c80cf2f00cb30cd300c800f1000c0f0300c334c0f2
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc3c30cf0cc3f300f3c03cf30f003f8c33ef0cf8303e00fc8c03e00cfb3033
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 4603917217
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc8ff2f3cb0f233c83f2c0c8ccdf3340f100c3c30c3c40f2
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cf0f0c3f30ffc3cc33303c0fec0f8c3ec3fbc0f
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 4603941217
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f3f7032f0cb0f1f0f7c3100c3c3003c4cfd
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33f03cc3e03fbff2cfc8ff2c0fb0fe
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 4603949217
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3effcb03ecfcbcf20fc8ff2c0c8cfdf3f40f100c3c30c3c4cf2
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cc33f03fccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 4603957217
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb03233cbcf2c3c4cfd00c3c3003c7cfd
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f03cccf30f80fe3fcbff2c0fb0fe
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 4603981217
noncomputable def c1223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdcfc4ff1ffc70f100c3c3003c43f1
noncomputable def c1223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cf2f3cbffd0ff73fd3ff7032
noncomputable def c1223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1223tll c1223tlr
noncomputable def c1223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec3f8cfef3f8c3e3fcbff2c0f80fe
noncomputable def c1223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3ffbffe30ccccf
noncomputable def c1223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1223trl c1223trr
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1223t⟩
theorem c1223tll_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tll.values = true := by
  decide +kernel
theorem c1223tlr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tlr.values = true := by
  decide +kernel
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1223tll c1223tlr (by decide +kernel) c1223tll_closed c1223tlr_closed
theorem c1223trl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223trl.values = true := by
  decide +kernel
theorem c1223trr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223trr.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1223trl c1223trr (by decide +kernel) c1223trl_closed c1223trr_closed
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 4603989217
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f233cbcf2cfc8cfdf3f40f100c3c30c3c7032
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf30cfc0ff33f3fe3ffb0fe30f80fe0ffbffe
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 4603997217
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233cbcf20fc8cfdf3f40f100c3c30c3c7032
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3cc33f03c0fec0f8c3ec3f8ccf
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 4667845217
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf2f3c83f2c3c703200c3c3103c7c32
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33f03cccf03fb0feffcb03e30f8c33
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 4923845357
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203c70f1c0cb3313cc70cc00c00cc0cc7f31
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f0fe30cfc0fc0f8c3ecfc8ff2ffc80fe
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 4923845397
noncomputable def c1228tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfdb261f834ef6c987e0d0009261f834d37400260700007e1f81c01e4987e0d3bdb000981c937400260700007e1f180000000006000007e091803f6c0026072cdd000981c
noncomputable def c1228tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3fe1f87401fbf87e1d0003a61f874b375f87e0d34dd7e1f83401fa987e1d0fdb7e1f834ef6df87e0d00097e1f834b374987e0d34dd261f83401e5f87e0d24dd7e1f834
noncomputable def c1228tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2533265373236) c1228tlll c1228tllr
noncomputable def c1228tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2fe1f58e0000002de58002fe0958e0001f5bce08002800058e000a987d63b4dd0000382000005bce08fdb00003820001048ca0400043e3281b3740000e08000256f382
noncomputable def c1228tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x24987db08079261f6c293740025b0acdd00096c2d3740025b0807b261faae01edf87eab807b0000aae00010fade58fdb43f0ca601edf826abbbdb00096c2
noncomputable def c1228tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68335510) c1228tlrl c1228tlrr
noncomputable def c1228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1228tll c1228tlr
noncomputable def c1228trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3c3f5eda01fa9867b680038015edab375f87db0b4dd7e1f6c2000f04d7b680797e1f6c2ef6df87db0b4dd261f6c29374987db0acdd261f6c20025f87db0a4dd7e1f6c2
noncomputable def c1228trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x43f0fcb000f0fc3f2c003c12bb3f6e9a000349c003800bb3f000f0faecfc00043f048300010fc247fb6380004833f6c04c33f8fdb43f0cfe6e8e000120fb668000d27
noncomputable def c1228trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34089311962) c1228trll c1228trlr
noncomputable def c1228trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b668130feb6e9a04c3fac1268130feb3f7a04c2d9cfdec3f0b673c9a04c3facfde8130fdb01fb0fc3f6c07efe1fb5701fbf826d5c07ea61fb5701fa04c3f6cfdec3f0fdb
noncomputable def c1228trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xed9b0fc35fdba6c3f0d7f6e9a04c35fc126c3f0d7f3c9b0fc35fc1268130d7f3c9a04c35fdba6c3f0feb3c9b0fc3fafb66c3f0feb000f0fc25dfb668130d7f
noncomputable def c1228trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79125483499) c1228trrl c1228trrr
noncomputable def c1228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33957088087) c1228trl c1228trr
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4113276466882) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3f0fa61f87e004c21f5c12b0017f8240048000), (unpackWindows 15 3 5 0x7ef407ee9bab37526ebbdb1fb601e40049ba6f6cd3c9a09340038000), c1228t⟩
theorem c1228tlll_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tlll.values = true := by
  decide +kernel
theorem c1228tllr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tllr.values = true := by
  decide +kernel
theorem c1228tll_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2533265373236) c1228tlll c1228tllr (by decide +kernel) c1228tlll_closed c1228tllr_closed
theorem c1228tlrl_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tlrl.values = true := by
  decide +kernel
theorem c1228tlrr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tlrr.values = true := by
  decide +kernel
theorem c1228tlr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68335510) c1228tlrl c1228tlrr (by decide +kernel) c1228tlrl_closed c1228tlrr_closed
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1228tll c1228tlr (by decide +kernel) c1228tll_closed c1228tlr_closed
theorem c1228trll_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228trll.values = true := by
  decide +kernel
theorem c1228trlr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228trlr.values = true := by
  decide +kernel
theorem c1228trl_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34089311962) c1228trll c1228trlr (by decide +kernel) c1228trll_closed c1228trlr_closed
theorem c1228trrl_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228trrl.values = true := by
  decide +kernel
theorem c1228trrr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228trrr.values = true := by
  decide +kernel
theorem c1228trr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79125483499) c1228trrl c1228trrr (by decide +kernel) c1228trrl_closed c1228trrr_closed
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33957088087) c1228trl c1228trr (by decide +kernel) c1228trl_closed c1228trr_closed
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4113276466882) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 4923845557
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcb3f23fcbcf2c0c8cf20fc8ff10fc73f103c403003f30fcc3c7ff1
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fffe30ccccfcffbcfe0ffb0fe30f80fe33f8ffe
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 4923845597
noncomputable def c1230tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f200fcbc0320c3c8f0f23fff3fffc000c3c0fc0fff000f1
noncomputable def c1230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f8c03ef00f8303e0ffc8fff23cfcbf3f203fcbfff2
noncomputable def c1230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1230tll c1230tlr
noncomputable def c1230trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f33c03fcffecc0ccf3f3f0ff80ffef03f803fe30ff8cffe
noncomputable def c1230trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffcf0cf3cf3cf0c33cf0cffc33ff3cf
noncomputable def c1230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258063) c1230trl c1230trr
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1230t⟩
theorem c1230tll_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tll.values = true := by
  decide +kernel
theorem c1230tlr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tlr.values = true := by
  decide +kernel
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1230tll c1230tlr (by decide +kernel) c1230tll_closed c1230tlr_closed
theorem c1230trl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230trl.values = true := by
  decide +kernel
theorem c1230trr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230trr.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258063) c1230trl c1230trr (by decide +kernel) c1230trl_closed c1230trr_closed
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part181
