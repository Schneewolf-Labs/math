import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def c1149M : Machine 4 := unpackMachine4 9538039207
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300fc03003cc3d000003100f40f2
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 10821239207
noncomputable def c1150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003bc0330f400000c40f2
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1150t⟩
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 1) c1150t.values = true := by
  decide +kernel
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 10837239207
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f003bc0330f400000c40f2
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 10869239207
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ff0300fbc03f30cc3d3cf403100000c00cc40f2
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 21058039227
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c031000000c0330c3d
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 21058039247
noncomputable def c1154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3d0cf4f3d00c433100000c0033003d
noncomputable def c1154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfccc3f00cf03fc0fcc3
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  decide +kernel
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 21058039287
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f30fc33ff30fc03fc0c03f3cf433130f40cc00000c000c40f2
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 21058039327
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30cc3d3cf40cc000030000c40f2
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 21058039347
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30cc3d3cf403100000cc0cc40f2
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 21058039387
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfff03f00c303f30cf3d03c803100000cc30f4003
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 21058039427
noncomputable def c1159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f40f2f00c0fc0003c0030f0031
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  decide +kernel
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 21058039447
noncomputable def c1160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c400003f0c3d
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  decide +kernel
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 21058039487
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0300c400003f0c3d
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 21058039527
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc33cf433130f40fc00003c000c40f2
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 21058039547
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f130f4cfd0ff0ffc00000fc33f0031
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f03c83f2f00fc3f
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 21058039587
noncomputable def c1164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3fff0cc3ff30c303fc0c3c3000cf3d03c803100000fc30f7c03
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1164t⟩
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  decide +kernel
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 22338039207
noncomputable def c1165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03cbc0330f400000c40fd
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1165t⟩
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  decide +kernel
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 23637239207
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3ff00ff03f30cf3d03c8031000030030f40ce
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 23669239207
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff30fc03fc0ffc303c8c3d3cf403100003c00cc40fe
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 773239527
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3130f703c0000cc0f300031
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cccce3cf7f3d03cbcce
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 21262839207
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f40310000cc0f303c31
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3cfccefcf40f2333bc33
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 789239227
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc7f3310fcc7fc31fc0c40c310ccc43f0c33f00330c33300000000c00c0c030f000031
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff333f0ccf3333ff38fcce3cf38f0333c3383c3d003cbfff1ff3c7f3f10c0f40cce
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 789239267
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4031c0c4f0c000030ccc33f0c
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccccef338cf2f0f40f2c3cbcf2
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 789239287
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c7031f0c4f0c000030ccc33f0c
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f33bc3303cfcf203cb0f233c8cce
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 789239327
noncomputable def c1173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3c7f3f1fccc7ff31fc3c40031fc0c4330c000000c0c0fc33fc31
noncomputable def c1173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3333fcccffce3c0ccfc333c338fcce0c0f43c3d003c8f3ce
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1173t⟩
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  decide +kernel
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 789239347
noncomputable def c1174tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c7f031030c43f0c00000330c03c300031
noncomputable def c1174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc4f3f1fcfc4fcf1ffcc4f0f1fc3c7fcf1
noncomputable def c1174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c1174tll c1174tlr
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcccf3330fcccfc333ff38f0330ccccf3ce3f33833ce003c8303d030f43c3d3c3383fce
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1174t⟩
theorem c1174tll_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tll.values = true := by
  decide +kernel
theorem c1174tlr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tlr.values = true := by
  decide +kernel
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c1174tll c1174tlr (by decide +kernel) c1174tll_closed c1174tlr_closed
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 789239367
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc7fff1ffcc7f0f1ff3c7f031ff0c43f0c00000330c000c7f331
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3333fcccffce3c0ccfc333c338fcce0f0f400f203038f3ce
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 789239427
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcf0031f0c433c0000cc0f300f3c
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f33bc3333cc0f20cf4f3dfcf4cce
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 789239447
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f10cfc4f3f13c3c7fc31ffcc4fcf1fc0c43f3c000c4333c000000f0003cf00c31
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0ccff333ff380fce0ff38f0333f33800f23c338303d3ffc7fff10f0f433ce
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 789239467
noncomputable def c1178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33bc33f3c80f233c8cce30f4031f0c4f3c000033cfcf3c3d
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1178t⟩
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  decide +kernel
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 789239487
noncomputable def c1179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f3380f2333bc3330f4031f0c4f3c000033cfcf3c3d
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1179t⟩
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  decide +kernel
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 789239567
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf1fcfc7ff31ff0c7f331fc3c40031fc0c4333c0000003000fcf00c31
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccff333ff38f0333f0cc0cce3f33800f20c0f43c3d3c338f3ce
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 792439207
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f3380f2333bc333cf7c3d0cf7c31000003130f7f3d
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 2078839207
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc430f10f3c433f1000c7f03100000c0c0333003331
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3c0cc033303ccc03ce003c8f0ce033380fce
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 14878839207
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf40310000cc0f303c31
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff3cc33f3cffc3303c8ccef338cf3
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 821239227
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4fccff30031c3303cc000000c03333cc
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3c8cfef3fb0f230f7c3d03c8cf2
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 821239327
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc7f031ff0c7ff310cf303fcc000000c0003c300031
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff333fff8f0333f0ccf0fe0c0f43c3d003c8fcfe
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 821239427
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbc3df0c4c3d03cbffc0ff0ffc33f0000f003c3cf3f0031
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 821239467
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ccc3d03c8cfefff003100003fc3ff3c31
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 837239527
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d0ccf7f031000c4f0310c0f7f0c0300f030c000003c0003c303c03c
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cff0f3fc338f0330c3cff00e0c33800f2fccf7f0323c038f0ce
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 21326839207
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3d30cb33df0f433d3cf7031f0c7cc00000cc000c4c3d
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cf03fc0cfc3333cfc0e3338cf203cb0f2f3cbcce
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 853239227
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3d9766ad00000008a0400380026953b700016d4000916cbb4000256b2ed01a9380002813b705b5ace007680b4c243b7002dace007696cec2400000000400000597091c01db6b3b090edc5ad6b38
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x76dacb4db01da000122c07696cb4db000e5b2e0d8ed496d672e3b536b59cb8003dacb8363b52001687800000453820000bb2ce08076dad65e101da02d978407696d65e13b520000e08ed480b672e
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93808073) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5ad62dad65d805b5acb2d9600140010000), (unpackWindows 4 3 5 0x1da76a40038000), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93808073) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 853239267
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c7031f0c4f0c000030ccc33f0c
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccccef338cf2f0c80f2c3cbcf2
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 853239287
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d00c7031f0c730c3c3300c000000c0c33f0c
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3f338033f0cfcf2303b0f2f0c80f233c8cce
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 853239327
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4242281000e0009e54003ae9683c7a4e0000a04000000228101de02d2c90077d974b24000000004000005a1210000014b42470003969683c
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1df684922cef4d2cba363bd34b41b28077800048b00000114e0800048453827a5a5a59705e96ae965c13bd20000e08ef48005a1e
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1009002389) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xba58b4b59740169684a96852cb000b09080010000), (unpackWindows 4 3 5 0x1de77a40038000), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1009002389) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 853239347
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3d3f0f4303dfc0f40c3dfcc30003100000330c3cc33f031
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf333fccccf033fc0cc3333fc3c8f0cefc0c800f23c3cbf0ce
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261181) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261181) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 853239367
noncomputable def c1195tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x96cf15959e740073e02d6789000074948103c1cf25679251b0000059e4941c0000000000800000048b58200000020416080001cf00559e24
noncomputable def c1195tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x741608f150000105821404000700008f150001cb5823c5400000000850125b3d965679d096cf79959e743c91c0000140400002d608501
noncomputable def c1195tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165816567176820) c1195tlll c1195tllr
noncomputable def c1195tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf74d5202d9590001d67922d44f74d000159593dd35e48b6564f74d2d6799493c96d25203cb4f25b49480b413dd34559e6524f74d65679949
noncomputable def c1195tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1cf2400001c08f74d799659593dd3567996564f74d2d9659593dd3522d96564f74d80b659593dd3456596564f74d65965959
noncomputable def c1195tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 271910090201433) c1195tlrl c1195tlrr
noncomputable def c1195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 266474164096813) c1195tll c1195tlr
noncomputable def c1195trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1b3dd80b656360073de4948099b3dd005656366cf7522d958d800007922d61e0000160851c080000792507021cf240005587800005204161e
noncomputable def c1195trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6cf756792354800072d67923e3c96d959e48f9b3dd59e656366cf74b65958d9b3dd659656366cf75e65958d800071567923e
noncomputable def c1195trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 479237108028982) c1195trll c1195trlr
noncomputable def c1195trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1b3dd65958d7a6cf7602d635e9b3dd15958d7a6cf74b65635e9b3dd00558d7a1cf25480b6d6873c952041b5a1cf25480b59b9b3dd48b58d7a
noncomputable def c1195trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x25b3de494760c96cf2d679d4b25b3d959e752c01cf8105890b0073c0000242c01cf48b5890b0073e02d6242c96cf15679d4b
noncomputable def c1195trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 479238785699194) c1195trrl c1195trrr
noncomputable def c1195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127309157948250) c1195trl c1195trr
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2180866) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 30 3 6 0x49481959e2d678559e59e65e65965964b6591596602d948b6401597995996562d95856568105a02d648b58015679251679252041480b7922c000541608b582000080000), (unpackWindows 7 3 6 0x1b3dd3c96c96cf0073c73c90001c0000), c1195t⟩
theorem c1195tlll_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tlll.values = true := by
  decide +kernel
theorem c1195tllr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tllr.values = true := by
  decide +kernel
theorem c1195tll_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165816567176820) c1195tlll c1195tllr (by decide +kernel) c1195tlll_closed c1195tllr_closed
theorem c1195tlrl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tlrl.values = true := by
  decide +kernel
theorem c1195tlrr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tlrr.values = true := by
  decide +kernel
theorem c1195tlr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 271910090201433) c1195tlrl c1195tlrr (by decide +kernel) c1195tlrl_closed c1195tlrr_closed
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 266474164096813) c1195tll c1195tlr (by decide +kernel) c1195tll_closed c1195tlr_closed
theorem c1195trll_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trll.values = true := by
  decide +kernel
theorem c1195trlr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trlr.values = true := by
  decide +kernel
theorem c1195trl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 479237108028982) c1195trll c1195trlr (by decide +kernel) c1195trll_closed c1195trlr_closed
theorem c1195trrl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trrl.values = true := by
  decide +kernel
theorem c1195trrr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trrr.values = true := by
  decide +kernel
theorem c1195trr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 479238785699194) c1195trrl c1195trrr (by decide +kernel) c1195trrl_closed c1195trrr_closed
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127309157948250) c1195trl c1195trr (by decide +kernel) c1195trl_closed c1195trr_closed
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2180866) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 853239427
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c4c3d3cf3f3c00c4c3cf0f0cc00003c00f30033c
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccccef33bc33f0c80f20cf4f3dfcf7c0e
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 853239467
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33333bcce33cbc3203cbcf230f4031f0c4f3c000033cfcf3c3d
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 853239487
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7f3c00c433c0000c3cf0f0f3c
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccccef0c80f2f03bcce
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 853239527
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a04003bd557b4000e5955ed1a93800028100012abe270076d5eaaa40000000040000055f11000000aabe27007680b2aa4
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db57c522ced4aaaf5463b532abd518076800048b00000114e080004445382000e0009a54003be226953b520000e08ed4800591e
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65151617) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x5955eaa80b2abe32abd557d5ea000af8880010000), (unpackWindows 4 3 5 0x1da76a40038000), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65151617) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 853239567
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3d3305cd3bd20000e0800380027957a4e0000a040000002281000eccc1734075b18ccdc01d74633370000533099c00000000400000333099c01de02d3290075968ccdc
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x75d199bc301d65a66f0c077800048b3aee5a31998ebb80b466601d6c666f0c003969983e3aeec631998003b19982e0001984ce08ef48005a1e000f46660b8ebbd18c666
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x2d3346658cc80b4a660ccc0b46518c631800140010000), (unpackWindows 5 3 5 0xef01d677a40038000), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 856439207
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cccce03cbc0ef33bf3d0cf4f3d30f400000c7c31f0f7c32
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 2142839207
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3d3345e501d65a53364075d294cd900014cd33240000002281000e000965407580b4cd93aec00169000091699a3800254a668e0ebb1694a3000000000400ebb00b4a303aed4a528c16938000281
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x75d2994d301d602c2c9c07596994d301d65a32c9c075800048b00014cba47c075d28cb273ad25a51998003d29972e3ad202d1998eb4800581e00000114e080006699382000e5a65cb8eb4d294666
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1010525275010) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x52992d334cd294a1694016800140010000), (unpackWindows 4 3 5 0x1d675a40038000), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1010525275010) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 14942839207
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf7c32f0f433d3cf4031f0c4cc00003c00f300c3d
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff0cccf3f038ccef33bcf3
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 869239527
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffc000c43ffcfcff00ffc3fff3f0fc0cff3f03c000000fc03c3f0f3fc
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f33ffcffffefc3fbf3fe3c0cc00f2033c83f3d03cc4303dfc0c8f0fe
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 885239227
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4fccff30031c3303cc000000c03333cc
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcf233fbcfe03cb0f230f7c3df0c8cf2
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 885239267
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf43f3d000c7f0310c0f433cc3cf30f3c00000033c0fcf03f3cc
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcff0fe3c0cc33f3303fbc0feffcf7f032003c8f0fe
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 2) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 885239327
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4242281000e0009e54003aeb683c7a4e0000a04000000228101de02d6c90077d975b24000000004000005a1210000015b4247000396b683c
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1df684922cef4d6cbab63bd35b41b28077800048b00000114e0800048453827a5a5ad9705e96aeb65c13bd20000e08ef48005a9e
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1009002389) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xbad8b5b5975016b684ab6856cb000b09080010000), (unpackWindows 4 3 5 0x1de77a40038000), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1009002389) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 885239347
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3dfc0c4303d03cf7f3cc0000033cc3cf300031
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f33c0cc33f33cfccf0feffcf7f032003cbf0fe
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 885239367
noncomputable def c1209tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cc3cf303ccc3f333fccc3c333f0cc000000cc003f000ccc
noncomputable def c1209tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333d0fcf430f10f3c4303dfc0c403313ff33ffcc000c40f31
noncomputable def c1209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c1209tll c1209tlr
noncomputable def c1209trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3e3fcf8f33efccf80f3efc0f8033e00cc800f2033c8333e
noncomputable def c1209trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccf0333c3ccfcf300ffbf3fe3c3fbf0feff3fbfffe
noncomputable def c1209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261950) c1209trl c1209trr
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1209t⟩
theorem c1209tll_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tll.values = true := by
  decide +kernel
theorem c1209tlr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tlr.values = true := by
  decide +kernel
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c1209tll c1209tlr (by decide +kernel) c1209tll_closed c1209tlr_closed
theorem c1209trl_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209trl.values = true := by
  decide +kernel
theorem c1209trr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209trr.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261950) c1209trl c1209trr (by decide +kernel) c1209trl_closed c1209trr_closed
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 885239427
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc0003c00f0f3cfc
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc32f0c4c3df0f40f2
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 885239467
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc33f0c80f233f8031f0c4ffc00003fcfff0c3d
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 885239527
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c40f313fff3fffc000c7f3fc03ff033fc000000fc03cff03ffc
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffcff3feffff8f033033c8f0fe0fcf7f032003cbf0fe
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 2) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 1026039227
noncomputable def c1213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf2f0cf0f2f0f40f233c8031c0c4ccc000300cf330c3d
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1213t⟩
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  decide +kernel
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 1045239267
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3303c800ec03803100f40cc0000c003330c3d
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 1048439267
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f43313cc40310000ccc3f30c31
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccc0ce03cb00ecc3b0ce
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 1054839267
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c833130f4f3d3330fcc00000c00330031
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfc333ccff33c338033c03830ecc38c33
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 1077239267
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d00c433130f4ccc0f303c00000cc03f00fcc
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3fccccf3f3cc3fecff80fec0fb33ec3fbc33
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 1086839267
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c0f833130f4f3d0f30fcc00003c03330031
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f3cffbc3303fb0fe0ffbf33
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 2306039287
noncomputable def c1219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33c03ccf203cb0f2f3cb03130f7ccc0000ccc00c7c3d
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1219t⟩
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  decide +kernel
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 8706039287
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f03c8c33f0cc03100f40cc0000c003330c3d
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 12546039287
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c833130f4f3d3330fcc00000c00330031
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f00f0c3f30ffccfcf330cfc333ccc00f
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 21506039287
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3d00c433130f4ccc0f303c00000cc03f00fcc
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fcff3ffcccf3f0cff33f3cf03f
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 25346039287
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2f0cc33130f4f3d0f30fcc00003c03330031
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff3fcfff333cfcf30fcf03f
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 1026039327
noncomputable def c1224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff303cbc33fccc03130f4ccc000030c3f30f3d
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  decide +kernel
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 1026039347
noncomputable def c1225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcff3303cbc3333cc33d0cc4c3d3f3000033303cc00c4f3d
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  decide +kernel
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 1029239367
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf30c38f3d03cbc330cc4fcc00c43c000000c03330c3d
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 1035639367
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3303c830e00c40003330c3d
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 1038839367
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf30fcff330c3bc3303ccf3d0cc4c3d3f300000f00ccc00c40f2
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 1045239367
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff30c3bc33fcccc3d3cf4fcc0000ccc00c40f2
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 1048439367
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff30c3bc33fcccc3d3cf4fcc0000ccc00c40f2
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 1054839367
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf300cc0f20c3bc3330f40310cc4ccc00000c03f30f3d
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 1067639367
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ef0cc33e33cbcf23cf8c3df0f7ccc0000ccc00c40f2
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 1077239367
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cc0f20cfbf3330f40310cc4ccc00000c03f30f3d
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 1083639367
noncomputable def c1234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff30cfbc33fcccc3d3cf4fcc0000ccc00c40f2
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  decide +kernel
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 1086839367
noncomputable def c1235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff303cfcf3f0cc0f20cfbf3330f40310cc4ccc00003c03f30f3d
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1235t⟩
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  decide +kernel
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 2306039387
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3cfff3f0ccf3d03cbf330cc4fcc00c43c000000c03330c3d
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 3586039387
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f130f7c3d00c70310000cccf3300f1
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f3fcbff233cbcf20fcbc33
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 4866039387
noncomputable def c1238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f03cbc3300c40003330c3d
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  decide +kernel
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 6146039387
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c3f3ffcc0f3f0cff33f3ccf3d0cc4c3d3f300000f00ccc00c40f2
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 8706039387
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc30ff0cff33f3ccc3d3cf4fcc0000ccc00c40f2
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 9986039387
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc30ff0cff33f3ccc3d3cf4fcc0000ccc00c40f2
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 12546039387
noncomputable def c1242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3cfff3f0cc0f200cff3330f40310cc4ccc00000c03f30f3d
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1242t⟩
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  decide +kernel
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 15106039387
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4fcc00c43313f00ccc00000c033003cc
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcf33fcfff30ccff333cf40f2f0cccf3
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 17666039387
noncomputable def c1244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3333cbcf20cfcc3df0f7ccc0000ccc00c40f2
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1244t⟩
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  decide +kernel
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 18946039387
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00c433130f43cc00000c03330fcc
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcff3ffcccf3f0cc333fccfcf3
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 21506039387
noncomputable def c1246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc33ffccc0f2f0cfcf330f40310cc4ccc00000c03f30f3d
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1246t⟩
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  decide +kernel
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 22786039387
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8f3d33f4ffd00c40f10000ccc3f30c3d
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 24066039387
noncomputable def c1248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc33ff0cff33f3ccc3d3cf4fcc0000ccc00c40f2
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1248t⟩
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  decide +kernel
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 25346039387
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff3cfff3fccc0f2f0cc0f330f40310cc4ccc00003c03f30f3d
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 1045239467
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4cfcf3f00310cf0f3c0000c3cf0f3f3c
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f038ccef338cf2f0f7c3203cbcf2
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 12546039487
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20cc4c3d3cf4ffc00000c033f0031
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03cf0ffc3c00ff0cff33f3ccc0f
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 25346039487
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3d3cf40f23ff003100003c033f0331
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3ff3cc3f3ffcccff
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 1026039527
noncomputable def c1253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccf3d03cbf330cc4ffc00c4cfc00003c00ff0c3d
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1253t⟩
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  decide +kernel
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 8706039547
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f43fd3cf40f130f40fd3ff0f3c33f0c3c000003c0cf0031
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cf0ffc3fccf303fcf3ffcfc3303c83f2fccfc0f
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 9986039547
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0cf4f3d33f40310fc43fc0000cfc3ff0c3d
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccff3ccff30fcbc3333cfff3
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 12546039547
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0cc4c3d3cf4ffc00000c033f0031
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333fcf300cfc33fccfff3
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 15106039547
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00c4c3df0f4cfc0003c00f0f3cfc
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fc0f20ff4ffdfff7c33
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 16386039547
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0f23ff7ffdf0ccc3df0f7cfc0000cfc00c43fd
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 18946039547
noncomputable def c1259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33fff40f2f0fcc3d0ff7cfc0000cfc00c4ffd
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1259t⟩
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  decide +kernel
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 21506039547
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc4c3d33f4ffc0000cfc0ff0031
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f03c83f2f0cccff
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 22786039547
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f2f0ccc3d0000cfc00c43fd
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 25346039547
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0cc4c3d3cf4ffc00003c033f0031
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f3f0cff33f3cfff3
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 1035639567
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cef0cc0f200380ce30c4c3d0000cfc00c4032
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 1045239567
noncomputable def c1264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3303c83cefccc03130f4cfc00003003ff0f3d
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1264t⟩
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  decide +kernel
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 1048439567
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3303c83cefccc33130f4ffc0000cfc00c4f3d
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 1051639567
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33203c83ce33c4ff10000cfc00c4c3d
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 1054839567
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3f0cc0f20f3833330f40310cc4cfc00000c03ff0f3d
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 1061239567
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3303c83fe00c400033f0c3d
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 1067639567
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffef3fbc3e33f83fef0cbc3130f7cfc0000cfc00c40f2
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 1077239567
noncomputable def c1270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cc0f20ffbf3330f40310cc4cfc00003c03ff0f3d
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1270t⟩
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  decide +kernel
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 1086839567
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3cc3f3f0cc0f20ffbf3330f40310cc4cfc00003c03ff0f3d
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 2306039587
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4ffc00c4cfc00003c003f03fc
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3ffcff333cf40f2f0cfcf3
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 3586039587
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30f7c3d03f40310000cfcf3f3031
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc33c3c8cf2f3c8c0f
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 6146039587
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf200cc33130f4f3d33f0ffc00000c00f00031
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cff3cc3f30ccff3303cfff3
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 8706039587
noncomputable def c1275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30f3ff3303cbc33f3cc03130f4cfc00003003ff0f3d
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  decide +kernel
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 9986039587
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff30f3ff3303cbc33f3cc33130f4ffc0000cfc00c4f3d
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 12546039587
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff3cfff30ccc0f2f0cff3330f40310cc4cfc00000c03ff0f3d
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 15106039587
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff03cbc3300c400033f0c3d
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 18946039587
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffcc3d03cbcfc0000cfc00c7c33
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 21506039587
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc3fffccc0f2f0cfcf330f40310cc4cfc00003c03ff0f3d
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 22786039587
noncomputable def c1281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fc3f2f0cfcff3ff4c3d33f40310000cfc0fc40f2
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  decide +kernel
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 25346039587
noncomputable def c1282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcfff3fccc0f2f0cfcf330f40310cc4cfc00003c03ff0f3d
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  decide +kernel
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 4949239207
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f43c3dcf0f430fdcc0c4303d00000f300000c7303d
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30f3c0ccf3333c03fc0f2cf3f7c032003cbc0ce
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 4981239207
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3cf3cfccf00ff03fbc032003c8f0330c3f4303d0fcf4003100000f3c0cc0c43ffd
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 8770039327
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33f40f2f0cc031000000c3030c3d
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 8770039347
noncomputable def c1286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc3333f40f2f0cc03d30f4c0c000000c00c40fd
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  decide +kernel
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 8770039387
noncomputable def c1287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03cbc33003cc3d0000c0c00c4cfd
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  decide +kernel
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 8770039527
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f433130f4f3d3cf00fc00003c030f0031
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcf303cbc33fccfff3
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 8770039547
noncomputable def c1289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c3f233f40f2f0cc0f130f4c3c000003c00c40fd
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  decide +kernel
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 8770039587
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d3cf4f3c000030030f0031
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff0f033fcf303cbc33fccfc0f
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 12610039207
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f00cfc33003ccfd03c80f1000003130f43f2
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 21570039227
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcf2f0cf0f2f3f40f233cbc3dc0c4c3df330000c030ccc00c4cfd
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 21570039287
noncomputable def c1293tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43cc3f30fc00000cc00f00ccc
noncomputable def c1293tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffd03c8cfd30f433d3cf43fd
noncomputable def c1293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1293tll c1293tlr
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcffc3fccff0ffff3ff0ff33fffcccf3f3ccff3c0fc0ff
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293tll_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tll.values = true := by
  decide +kernel
theorem c1293tlr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tlr.values = true := by
  decide +kernel
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1293tll c1293tlr (by decide +kernel) c1293tll_closed c1293tlr_closed
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 21570039327
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd30f4f3d33f4fcc000030c3330031
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 21570039347
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0cf4f3d33f40310cc43cc0000ccc3f30c3d
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcff3ffcccf3f0cff33f3cfc3f
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 21570039387
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d3cf4cfd3f3003100000c03330331
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part077
