import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part163
noncomputable def c1144M : Machine 4 := unpackMachine4 21647148817
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33c0fcccefff7c32f338c3d0ff7cf000c0cf003c4ffd
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 1173548837
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf13c33f0c03c4c0cf0300f000c3030c3c030c
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef0cfc32f038ccef0f4cfd3fc7ff130f7cfd
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 1173548857
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33bc3330f7c32333bf0c03c730c00c030c3c330f1
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 1173548937
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3323fcc83c3d3c0c8fc320fc3000f1000c00c0c0cc30303d
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf3fc0cffc333f338f3ce3ff3bf333
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 1173548957
noncomputable def c1148tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c433310fc30ff0cffc30f30cfcc33f00c000c0f00c0cc300f0c
noncomputable def c1148tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0f7f0fd030f43c3d3f0f4303d3c0f4f3f1003c4f0f13ffc7f03d
noncomputable def c1148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c1148tll c1148tlr
noncomputable def c1148trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33bf0ce3fccbff32fc038f332fcccbf032ffff4f0320ccc83f32
noncomputable def c1148trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3fc3ccf3f3fcfcfffcefc0cc3fce3cf3bf3ce3ff38f0f3
noncomputable def c1148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1148trl c1148trr
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0xfcf0c0), c1148t⟩
theorem c1148tll_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tll.values = true := by
  decide +kernel
theorem c1148tlr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tlr.values = true := by
  decide +kernel
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c1148tll c1148tlr (by decide +kernel) c1148tll_closed c1148tlr_closed
theorem c1148trl_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148trl.values = true := by
  decide +kernel
theorem c1148trr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148trr.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1148trl c1148trr (by decide +kernel) c1148trl_closed c1148trr_closed
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 2) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 1173548977
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3203038f0323f0c8f332003c4303d000c0330c0fc303c3d
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf3fc0cffc333f338f3ce3ff3bf333
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 2) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 1173549037
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33333bccefff43fd3ff7c3203c4f3cfcf3cf000c0cf00cf0c3d
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 1173549057
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccef0cfc3230f7c3d33380f133c4f3c00c033cfcf3cf1
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 1173549137
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33bf0330cff4f0323c33800f103fc4333c000c003f0033f0303d
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 1173549157
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff320cc38fc32033f4f0323ccc800f10c0f4333c000c00c3c0fcf03c3d
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcffff3ffccff0f3ff3cff033ff0ccf3ce3c338fcce3ff3bf333
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 2456748817
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f4cf100c303003c7cf1
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fccef0cfcf2fcf7c3233c8cce
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 15256748817
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0cf4f3dfcf4c3d00c3c3003c7c3d
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffccef0cfc0ef0c8cf2f3c8cce
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 2463148817
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d0fc4ff1ffc40f133c40f000c3030c3c3cf1
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f333bccef3f7c32f03bc33
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 15263148817
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff33bc32333bc333ff4c3d0ff7cf000c0cf003c7ffd
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 1189549137
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccfef3fbffe3ff7c3230f4cfdf3f7c3e
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 1205548837
noncomputable def c1159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333fbcfe30f40f1c3c7c323f303cccf300cc00c000cc333fcc
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1159t⟩
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  decide +kernel
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 1205548857
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43cc00c00ccc3333cc
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f8cfef3f8c3230f40fdc3f7c32
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 1205548877
noncomputable def c1161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd0fc4c3dff303cc3f300f13330ff0ffc3cf000c0cf00fc3ccc
noncomputable def c1161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc33cffbcfe0ff8ffec3fbc3e03fbc323ff7ffdc0f8cfe
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1161t⟩
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tl.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161tr.values = true := by
  decide +kernel
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 1205548937
noncomputable def c1162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf032003c4303d0f0f433cc000c00c3003c303fcc
noncomputable def c1162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3ff0cfff33fcfccfffe3fcc8f0fe3f3fbf033
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1162t⟩
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tl.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tr.values = true := by
  decide +kernel
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 1205548977
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd003c403f10c0f43ccc000c00cf00c33033cc
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0ccff3e3c3f8f33e3c0c8f03e00cf80f3e
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 1205549037
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc3230f4cfdf3f7c3e
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 1205549057
noncomputable def c1165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc3233f7cfdf0f8c3dfff00f10ff003033f3cfc3ff3c3d
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1165t⟩
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  decide +kernel
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 1205549077
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3233fbcfefff00f100c03fc3ff0c3d
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 1205549137
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c7cfc00c03f033f03fc
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfefffbc3e33f4ffdf0c8cfe
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 1205549157
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc4c3d0ff0ffc00c0cfcf3f3ffc
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefffbc3e3ff7ffdf0c8cfe
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 1205549177
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03303ff8fffe3c3f83ffd3c0c8f3fe0c0f400f103fc433fc000c00ff00fff033fd
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 1208748817
noncomputable def c1170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3233fbcfe0ff4ffd00c00f130f7ffd
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1170t⟩
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  decide +kernel
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 2498348897
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f0ccc3d03c70f1f0cb0cc0f3300c00c000c03333cc
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fff3003f3f3c3cc3f33fcc0cf
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 8898348857
noncomputable def c1172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30f7c32f0cff0c03c730c00c030c3c330f1
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1172t⟩
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  decide +kernel
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 8898348897
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfff2c0cff323cf7c32f3c80f13c33f0cf0300300cc0c0c0c30c3d
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff03ff0ff33cff30fcf3f333cff3303cf0f3f3cfff3
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 8898348937
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cbf3203c4c3d3cf430c3c30c0c00c000cf033f0c
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff3ffcbc33fccfc0f
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 8898348997
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff2f0c8c3d3cf7f32fc3030c3c30c0c00c000cf0300f1
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc0ffc3fccf003c3f3ffcc0f3f0cff33f3ccc0f
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 8898349057
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc3230f7c3df0cc0f133c4f3c00c033cfcf3cf1
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 8898349077
noncomputable def c1177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff3cbc3233cbc3303c4f3cfcf3c3c00c0c3c0cf0c3d
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1177t⟩
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  decide +kernel
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 8898349097
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c8f3d03c4c3df0c833c3cf0c3c00c0330f0f3f3c
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccffc3cccf0f3cff3ffcccf3f0cff33f3cfc0f
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 8898349197
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3c8f3d03c4c3df0c833c3cf0c3c00c0330f0f3f3c
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffc3c0cff33c3f3ffcc0f3f0cff33f3cfc0f
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 10178348817
noncomputable def c1180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0cccf2f3cbc0ffcf433d3cf4c3d00c00f1f0f7c32
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1180t⟩
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  decide +kernel
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 11461548817
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f7cf10fc4ff1c3c00f100c303003c0cf1
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff0ef0ccccff03830e33f7cfdf0c8f0e
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 15298348937
noncomputable def c1182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc32f0cccfff0300f100c000c3030c3d
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1182t⟩
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  decide +kernel
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 21698348837
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff30f40f1c3c7c323f303cccf300cc00c000cc333fcc
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 21698348937
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3dff300f10f30cccf330fcc3c33c0c0c3000c00c03303033f0c
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffc3ffcffcfff3cfc33fccfcf2f0cbf32ffcbff3
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 21698348957
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff3c0c833f2fc0cc303d000c033cc003c40f3d
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 21698349097
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc32f0cccfffff00f100c03fc3ff0c3d
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 207468877
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f13333ccc00c00f0c3c00f1
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003c03bc0e000c03230f4cfdf3f7c32
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 3845868897
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf1c3c0ccc00c303003c3ccc
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c032f0cbc0ef0f4cfd3fc7ff130f7cfd
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 3871468897
noncomputable def c1189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c1189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff4c3d33f7cfdcfc4ff103c70f10fc7ff1
noncomputable def c1189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1189tll c1189tlr
noncomputable def c1189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03b0f20fcb3f2c0cbc323ff7ffd00c80f2
noncomputable def c1189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fc03cc0ff338fceff3bc0f
noncomputable def c1189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1189trl c1189trr
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1189t⟩
theorem c1189tll_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tll.values = true := by
  decide +kernel
theorem c1189tlr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tlr.values = true := by
  decide +kernel
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1189tll c1189tlr (by decide +kernel) c1189tll_closed c1189tlr_closed
theorem c1189trl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189trl.values = true := by
  decide +kernel
theorem c1189trr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189trr.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1189trl c1189trr (by decide +kernel) c1189trl_closed c1189trr_closed
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 3877868897
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3300f1c3c70f000c3c3003c0ccc
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cbc32f0f8cfd3fc7ff130f7cfd
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 5506668897
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03fc3df3c4c3df0c80f1c3c4ccc00c3030f330cf1
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 7711468897
noncomputable def c1192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fc32303800f03c4c3d00c0c3033300fd
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1192t⟩
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  decide +kernel
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 7743468897
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d3f300f130f4f3000c0c300cc0ccc
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc03f30f033cc3ef0cbf32f3c8f3e
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 10245868897
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f3300f133c40cc00c303003c0ccc
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0cbc0e003c03230f7c3d33f4c32
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 10277868897
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc7ccc03c40cc00c3c3003c0ccc
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fc3e003cc3233f7cfd00cbc32
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 11906668897
noncomputable def c1196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff0c8003300c0f100c000c3330c3d
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1196t⟩
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  decide +kernel
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 14092268897
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f7ff130f73f1c3c43f13fc7cccf3c0cccc3c003030c00f033c00f1
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f333bcce303bc32c03bc0e00c8ffdfff43fd33f7cfdcff7032
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 14108268897
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd303f400f100fc4303d003c000cc000c03030cc0c030cc
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ff300e3c038003f00038c00e000c830323c0c8300e
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 14140268897
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f00fff303e3c0c833f2303f800f10c0f430cc000c3303003f30c0fd
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 18306668897
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc003300fc3df3c4c3df0cb0f1f3300f1c030030c0c000c3330cf1
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 20495468897
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff7c3233380f100c0cf03330c3d
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 20527468897
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3233fb03f03c4c3d00c0cf033303fd
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 23045868897
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa0001234002e72d48d2a6c006799000000032810001968ca0405983edda82cd4007e8d0000032d71400000000600000672d180000a001e09005483eddd8
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4db80003f9e6aa0000fff2a6c007dbc80580000c9f001c00672dc00280196c22cd4007db480548339b36000bf6ee734054800038200000ce5ae805983ed56e
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 802929061) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf833900320fb73968000), (unpackWindows 6 3 5 0xa9b00b32cd402a40028000), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 802929061) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 23055468897
noncomputable def c1204tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c40fcc0ff3003cc000c00ff00c33033cc
noncomputable def c1204tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc8f0f200fc8f0320c0f433fd0fff430f2
noncomputable def c1204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1204tll c1204tlr
noncomputable def c1204trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fcffce300fcf0ce03fc83ff23ffc8f3ce
noncomputable def c1204trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffc0fff33ffcc3ff303ffc0ff00fffc3ff
noncomputable def c1204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c1204trl c1204trr
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1204t⟩
theorem c1204tll_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tll.values = true := by
  decide +kernel
theorem c1204tlr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tlr.values = true := by
  decide +kernel
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1204tll c1204tlr (by decide +kernel) c1204tll_closed c1204tlr_closed
theorem c1204trl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204trl.values = true := by
  decide +kernel
theorem c1204trr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204trr.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c1204trl c1204trr (by decide +kernel) c1204trl_closed c1204trr_closed
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 23077868897
noncomputable def c1205tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1533cae910002e66b72401520cae9100004e6b614000000006000004e6b180000009ad8500028007724
noncomputable def c1205tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04a98cf33b4c2a639cced30a98e673b4c2a62004ed30a988273b4c2a6339ced30a988333b4c
noncomputable def c1205tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22790978116) c1205tlll c1205tllr
noncomputable def c1205tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a6339e5768a9880195da2a6209e5768054cf335d2000b99cd6e805483335d201539ccd7480004e735b2015399ce2b800002735b2015209ce2b8002800048d000b39ad2340548000382015339ce2b800280135ba
noncomputable def c1205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81146497) c1205tll c1205tlr
noncomputable def c1205trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a680ce66bca9a4e799af2a6999e66bca9a00199af015d3cce6bc05767339af2a6809e66bc00666739af001809ce6bc0064e739af015c000267ca9883395da2a633ce5768a98e7395da0018004e6bc05703339af
noncomputable def c1205trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4c6d9ce733d31b0339ccf4c6d3ce733d31b4e79ccf4c6c006733d31b0279ccf4c6d99e733d31b4f33ccf4c6d99cf33d31b0333ccf4c6c09cf33ca9a67399af4c6c000333d31b0013ccf4c6d39cf33d31b6733ccf
noncomputable def c1205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728616901039) c1205trl c1205trr
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728238626266) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xce733ce419ce6799cf209e400ce7339e660ccf339ce7304e6004e7358000), (unpackWindows 4 3 5 0x2a6202a40028000), c1205t⟩
theorem c1205tlll_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tlll.values = true := by
  decide +kernel
theorem c1205tllr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tllr.values = true := by
  decide +kernel
theorem c1205tll_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22790978116) c1205tlll c1205tllr (by decide +kernel) c1205tlll_closed c1205tllr_closed
theorem c1205tlr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tlr.values = true := by
  decide +kernel
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81146497) c1205tll c1205tlr (by decide +kernel) c1205tll_closed c1205tlr_closed
theorem c1205trl_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trl.values = true := by
  decide +kernel
theorem c1205trr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205trr.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728616901039) c1205trl c1205trr (by decide +kernel) c1205trl_closed c1205trr_closed
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 2) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728238626266) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 23087468897
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c8303d0cff43ffd00f3000f1000c00ff00c3300ff1
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc00fffc3fff3ff3fff8c03f00fc8f0fe3cffbf03f
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 24706668897
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8c3d3cf7c323330fcc00c03300c300f1
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fc3c3ffc80c3330cfc3
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 2668937
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf2ffc8f3df0cbf323f300f100c030c3330c3d
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 79468957
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c433f13fcc7ff31003c403ccf0f3030cc000c30030cc3300f31
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00ef000cf0320c3cb30f2f0cf4f0fd0c0f7303d00cf7f0fd
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 143468957
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff31f3cc4ff3103cc4f031fc0c70f31c00c703ccf0f3330cc000c030cc00f303031
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c003cc3cbf00e3c0c8f0fdfc3f430f2c0cf4303d00cf733f1c03c433f1fcfc7c33d
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 207468957
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f1003c433f13cfc403cc000c3c0f00c3300f31
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000c30f2fc03b003200cf4f0fdfc3f4f032
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 271468957
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c433f1ffcc7cf313fcc400f103cc703ccf0f3330cc000c030cc00f330f31
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc000fc003fc03830f2cc3c80003fc3f7c33d3c3f4033dfcfc4303dc0cf4f032
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 399468957
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d03cc400f10cfc430cc000c0f030fc0c003cc
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000cf00efc038f0320c3f4f0fdfc3f430f2
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 463468957
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0030c3cbf00e3c3f4303d00cf4f032003c7f03103cc403cc000c030cc3c0c433f1
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 719468957
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f1003c433f13fcc43f31cfcc7ff31f0f3003cc30f3030cc000c33030cc3300f31
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c033fc038c033cc3c8f0320c3cb300e3c3f4c0fdf03f4c33d0c0f4033df0cf7f0fd
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 783468957
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc400f1fc0c40f313fcc7c3cccc0c730cc000c030cc00f30f031
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00ef00ccf0320c3cb30f2f0cf4f0fdfcfc4303d00cf7f0fd
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 911468957
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc4303dffcc400f10cfc7c3cc03cc730cc000c030cc00f30ff31
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf033fc0cff00ef00cf30333c0c830f2f0cf4f0fdfc3f730f2
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 175468957
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc7ff313c0c7f03103cc7c3ccf00c730cc000c030cc00f333031
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0fbf0033c0c830f2cc3cbc33d3c3f4303d0cfc7f3f100cf7f0fd
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 303468957
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f1c03c433f1ffcc7cf313fcc400f103cc703ccf0f3330cc000c030cc00f330f31
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000ff0030000f30f2fc0fb00033c0c8f0fdfc3f7033d0c0f4033df0cf430f2
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 559468957
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0fbf0030c3c8f0fd3c0c8f03e0c0f400f10cfc403cc000c030cc03cc4033d
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 751468957
noncomputable def c1221t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0330c3cbf03efc3f4033d3c3f4f0320cfc40f31003c430cc000c3f03000f30303d
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1221t⟩
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  decide +kernel
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 815468957
noncomputable def c1222t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0fbf0333c0c8033d3c3f430f20cfc40f31003c403cc000c030ccfc0c4303d
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1222t⟩
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222t.values = true := by
  decide +kernel
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 943468957
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03efc0ccf03200cf4f0fd0c3c800f10cfc403cc000c030cc03cc4303d
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 1135468957
noncomputable def c1224t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0fbf0333c0c8f0fdfc3f430f20c0f400f10cfc403cc000c030cc03cc4033d
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1224t⟩
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224t.values = true := by
  decide +kernel
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 79468977
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc7c3f13cfc403f1c03c7c0f1c0fc730cc0003030ccc03c00030c00c000f0f03c000f1
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300c3f000c00c3c0c3bf00e00c3bc30e3c0c80032c00cb30fdcc0f430fdfc3f4f00e
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 207468977
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d33f4ff10fc73f1ffc7ccc03c70f000c00f033330f1
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3fc38003c00c30ecc3800e00cbc32f038f0e
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 399468977
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c3ffcbf32f3c830e3cf40f130f4ccc00c03303f33c32
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 463468977
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c433100c0cccf330f31
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30ff0e030c30e30f7c3df0c8f0e
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 527468977
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c8303d0c3f43cfd0f33000f1000c00cf00c33003f1
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc30030fc0c30330cf30e3ccc8f00e00c3bc003
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 591468977
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30c0c0c30c3bcf2ffc8003f0c8c3d3cf4fcc00c0ccc03c7f32
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 719468977
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f4ccc00c0c3030300f1
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc033c0cc30e003b00e303b30e
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 783468977
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3f0c830e03c40303330c3d
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 847468977
noncomputable def c1233tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x73655b56cd24d956d5b34001d5b56cd1cd91ed5b3493647b56cd0ab956d5b34001c7b56cd0002800782c000b5b560b1cd90007b240000000060000056d51809364001ec90ab91ed5b34
noncomputable def c1233tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5ab6aba039a03dab29726800091e00016ac1c580e6800091e6c9a0002479b24800038201560000e080029ed558d00016a8ca04002800058d000b5b5563400000f0716
noncomputable def c1233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1233tll c1233tlr
noncomputable def c1233trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1726dab69566c9b6ada558055dab69565c9a03da559b2680f6956039b6ada559b26dab6aca015603da5580e6dab6aca6c9a03dab28055dab6aca5c9b6adab280e680f6956
noncomputable def c1233trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1cd956d56db93655b55b6e4d91ed56db2ae47b55b6dcd91ed56db2ae55b55b6cab900076db7364001db6c0071ed56c39364000120c00700076c3001d5b55b0e4d900076db
noncomputable def c1233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982395843715) c1233trl c1233trr
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590883740362) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2d5b00f6adaa7b540038000), (unpackWindows 10 3 5 0x24d939b22ae40039b26ae4d039a02ac0028000), c1233t⟩
theorem c1233tll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tll.values = true := by
  decide +kernel
theorem c1233tlr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlr.values = true := by
  decide +kernel
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1233tll c1233tlr (by decide +kernel) c1233tll_closed c1233tlr_closed
theorem c1233trl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trl.values = true := by
  decide +kernel
theorem c1233trr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trr.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982395843715) c1233trl c1233trr (by decide +kernel) c1233trl_closed c1233trr_closed
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590883740362) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 1103468977
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f43f13fc7ff103c4cf100c0cccf333cf1
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cc0f3f03830e33f7cfdf0c8f0e
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 1231468977
noncomputable def c1235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc30e03ccc3d00c0ccc03c7c32
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1235t⟩
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  decide +kernel
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 95468977
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e000fcf2f0cbf32ffc80f130f4ccc00c03303f30f3d
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 415468977
noncomputable def c1237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc38003fccbcf2ffc8c3d3cf4fcc00c0ccc03c7c32
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  decide +kernel
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 607468977
noncomputable def c1238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc38003fccbcf2ffc8c3d3cf4fcc00c0ccc03c7c32
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  decide +kernel
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 1119468977
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc38033fccbcf2ffc8c3d3cf4fcc00c0ccc03c7c32
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 1247468977
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30c3bcf2ffc8033f0c8c3d3cf4fcc00c0ccc03c7f32
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 111468977
noncomputable def c1241tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00c033c3ccf030033c330000c3c030f30c3c0f0
noncomputable def c1241tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33030cc3c33000ccf3030c30cf0c33c0cc
noncomputable def c1241tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52236) c1241tlll c1241tllr
noncomputable def c1241tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf1003c4f0f1fc3c4f3cc0f330fcccff333f3cc
noncomputable def c1241tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf43c3dff0f4303d00fc4f3f1fcfc7f03d
noncomputable def c1241tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1241tlrl c1241tlrr
noncomputable def c1241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249036) c1241tll c1241tlr
noncomputable def c1241trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc32fc0c83c323f0c83032fc3f43cfdff3f4f032
noncomputable def c1241trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0fbf03e3f0fbfcf23cccbf332fc3c8f03e
noncomputable def c1241trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1241trll c1241trlr
noncomputable def c1241trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff00fff3efc00c3f3e0ccf8f33efccf8ff3e
noncomputable def c1241trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0ffcc33cf0c3cc30c30cf0c3fc30cfcc3
noncomputable def c1241trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258819) c1241trrl c1241trrr
noncomputable def c1241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1241trl c1241trr
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xfcf0c0), c1241t⟩
theorem c1241tlll_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tlll.values = true := by
  decide +kernel
theorem c1241tllr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tllr.values = true := by
  decide +kernel
theorem c1241tll_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52236) c1241tlll c1241tllr (by decide +kernel) c1241tlll_closed c1241tllr_closed
theorem c1241tlrl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tlrl.values = true := by
  decide +kernel
theorem c1241tlrr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tlrr.values = true := by
  decide +kernel
theorem c1241tlr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1241tlrl c1241tlrr (by decide +kernel) c1241tlrl_closed c1241tlrr_closed
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249036) c1241tll c1241tlr (by decide +kernel) c1241tll_closed c1241tlr_closed
theorem c1241trll_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trll.values = true := by
  decide +kernel
theorem c1241trlr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trlr.values = true := by
  decide +kernel
theorem c1241trl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1241trll c1241trlr (by decide +kernel) c1241trll_closed c1241trlr_closed
theorem c1241trrl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trrl.values = true := by
  decide +kernel
theorem c1241trrr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trrr.values = true := by
  decide +kernel
theorem c1241trr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258819) c1241trrl c1241trrr (by decide +kernel) c1241trrl_closed c1241trrr_closed
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1241trl c1241trr (by decide +kernel) c1241trl_closed c1241trr_closed
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 175468977
noncomputable def c1242tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4dd8b5ae1500f62d6b8542cd8b5ae150b361d6b8544dd803ae1500f61d6b8544dd875ae1500f600eb854000ab86f1300f600078540000786f0f000000001800001bc1c60000280078240000b86f0f0b3600eb854
noncomputable def c1242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5480003822cd8b5c2bb53762d70aed4dd875c2bb40f61d70aed2cd875c2bb40f62d70aed2cd803c2bb40f60000a9d03d803c2bb4002800048d0000000ca0400060e3281000bbc1d23537600f0aed
noncomputable def c1242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22731144284) c1242tll c1242tlr
noncomputable def c1242trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eca80075c27b2a001d70a6ca80075c20166b5c36c8a9b9d70db2001eb5c36c8a9bad70db2001e75c36c8002c3789a6001e03c36c8000437879600010de0e0800000f079601530de2e780599d70db2
noncomputable def c1242trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa9bae1b663001eb86d98c059ae1b6630166786d98c0078007643001e786d98ca9b9e1b6639b2ab5ad70aeca9d6b5c27b2ab5ad709eca9d6b5c29b2a03ad70aeca80eb5c29b2a75ad70aecaad6b5c2
noncomputable def c1242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2115943445954) c1242trl c1242trr
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2115942482818) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5c36786e1bc2d703ae003c16b59d6b01d7bc1c0038000), (unpackWindows 9 3 5 0x15370166003d376166c03d802a40028000), c1242t⟩
theorem c1242tll_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tll.values = true := by
  decide +kernel
theorem c1242tlr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tlr.values = true := by
  decide +kernel
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22731144284) c1242tll c1242tlr (by decide +kernel) c1242tll_closed c1242tlr_closed
theorem c1242trl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trl.values = true := by
  decide +kernel
theorem c1242trr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trr.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2115943445954) c1242trl c1242trr (by decide +kernel) c1242trl_closed c1242trr_closed
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2115942482818) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 431468977
noncomputable def c1243tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc330fc0c00c30f30c0c030f00c000c000f0000303c0c
noncomputable def c1243tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc320f3f400323c0c83c3d003c403f10c0f430fd
noncomputable def c1243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c1243tll c1243tlr
noncomputable def c1243trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c033e3ccf830033c0f83c3e3ccc8003e0c0f8fc3e
noncomputable def c1243trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcc30c30ff0c30f30cf3030f00cfc03ff00ff303
noncomputable def c1243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c1243trl c1243trr
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c1243t⟩
theorem c1243tll_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tll.values = true := by
  decide +kernel
theorem c1243tlr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tlr.values = true := by
  decide +kernel
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c1243tll c1243tlr (by decide +kernel) c1243tll_closed c1243tlr_closed
theorem c1243trl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trl.values = true := by
  decide +kernel
theorem c1243trr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trr.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c1243trl c1243trr (by decide +kernel) c1243trl_closed c1243trr_closed
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 495468977
noncomputable def c1244tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4303d0ff30ffcc003c403cc0cf3030cc000c00cf03c3300fcc
noncomputable def c1244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c8f0f23c0cbf03203cc8ff3d0c3f40f3d00cf4333d0fcf43cfd
noncomputable def c1244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1244tll c1244tlr
noncomputable def c1244trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf83f3e3c0f8033e0ccf83ff23ffc8f3f23f3c833f2fcfcbfff2
noncomputable def c1244trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc3fff0cf3c3fcf0c3fc30f30cfcc3fc00c30c33c30c33c3
noncomputable def c1244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c1244trl c1244trr
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1244t⟩
theorem c1244tll_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tll.values = true := by
  decide +kernel
theorem c1244tlr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tlr.values = true := by
  decide +kernel
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1244tll c1244tlr (by decide +kernel) c1244tll_closed c1244tlr_closed
theorem c1244trl_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trl.values = true := by
  decide +kernel
theorem c1244trr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244trr.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c1244trl c1244trr (by decide +kernel) c1244trl_closed c1244trr_closed
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 2) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 559468977
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc3f0c833e03c40303330c3d
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 751468977
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c4c3d33f4ccc00c3c30f033ccc
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 815468977
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf30cf8f3efcf8c3df0f7ccc00c0ccc03c7c32
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 879468977
noncomputable def c1248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cff3e0cf8f3ef0ccc3df0cbccc00c0ccc03c7c3e
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1248t⟩
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  decide +kernel
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 1071468977
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc83cfd3c0c8303d003c403f10c3f43fcc0cf300fcc3c3300030033c030cc00f30ffcc
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcc3ff33ffccf3f33f3cc33f3fcfccf0f3fc0cc30f30fcf8033e0ccf80f3e3fcf83cf3
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 255468977
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e030fff2fccbcf200f8c3d3cf4fcc00c0ccc03c7c32
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 447468977
noncomputable def c1251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e030fcf2f0cbf32ffc80f130f4ccc00c03303f30f3d
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  decide +kernel
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 639468977
noncomputable def c1252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c0c30cfbcf2ffc8003f0c8c3d3cf4fcc00c0ccc03c7f32
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1252t⟩
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  decide +kernel
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part163
