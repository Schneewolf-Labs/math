import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def c1140M : Machine 4 := unpackMachine4 3905588457
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccccfc0c0c33330f000c0c3003c03f0
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcfc4ff1ffc70f1ff3303103c43f1
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2f3083c2cf0b0c2c3f73fd0308cc2
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3ff030c0f3033c0c30f
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 3969588457
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f40fdc3c43f1cfc4fccc0c4c0c00c0c3033300f1
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3c303cc0cf030f0b3c2cff40c23308fc2
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 4033588457
noncomputable def c1142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c3c40fdc3f703100c0c3030300f1
noncomputable def c1142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cf030c3c3030f0b3c23f0b303
noncomputable def c1142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1142tl c1142tr
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1142t⟩
theorem c1142tl_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tl.values = true := by
  decide +kernel
theorem c1142tr_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142tr.values = true := by
  decide +kernel
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1142tl c1142tr (by decide +kernel) c1142tl_closed c1142tr_closed
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 4225588457
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031330c73ff00c0303c0ccf0c33f30000c33030030c333f0
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c0fc20ff080f0333ff403c2003c4c0fd333f433c2
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 4289588457
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303c3c03c2303f40cfd0cf08c031030c43f30000c330300c03000f1
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 2) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 4353588457
noncomputable def c1145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cc400f10f030c031330c733f0cffc33c30000c33030cfcc0300c
noncomputable def c1145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0303c3c0fc20ff0800030300803c2333f4cffd0000833c2
noncomputable def c1145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1145tl c1145tr
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1145t⟩
theorem c1145tl_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tl.values = true := by
  decide +kernel
theorem c1145tr_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145tr.values = true := by
  decide +kernel
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 2) c1145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1145tl c1145tr (by decide +kernel) c1145tl_closed c1145tr_closed
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 4417588457
noncomputable def c1146tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1146tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f733d03f73f1ccc40f1c3c703d
noncomputable def c1146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1146tll c1146tlr
noncomputable def c1146trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0b3c23f080c2cff40020c08cc2
noncomputable def c1146trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3cf03300c303cc0c00f
noncomputable def c1146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1146trl c1146trr
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1146t⟩
theorem c1146tll_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tll.values = true := by
  decide +kernel
theorem c1146tlr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tlr.values = true := by
  decide +kernel
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1146tll c1146tlr (by decide +kernel) c1146tll_closed c1146tlr_closed
theorem c1146trl_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146trl.values = true := by
  decide +kernel
theorem c1146trr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146trr.values = true := by
  decide +kernel
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1146trl c1146trr (by decide +kernel) c1146trl_closed c1146trr_closed
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 4545588457
noncomputable def c1147t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc0f0f0cf080ffd00f080fc2003c4300c300c433f0000c330300ffc0c0fd
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1147t⟩
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 2) c1147t.values = true := by
  decide +kernel
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 4609588457
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f703d03f4ff133c7cf1ffc40f1ff33031f03003030c0c0cf3330f1
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3ff33ccccf330c3ffc2cf08fc2f3080c2c308cc20f08333
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 4673588457
noncomputable def c1149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c233080fdc3f40c2c0c40f100c0c3030330f1
noncomputable def c1149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3cf330c3f30fff083330f0b3c23f0b333
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1149t⟩
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  decide +kernel
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 4865588457
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d30cf4c031003c403f10c03030cc000c33030033c03ccc
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c33c200ccc0f33033083cc2303f400c20c30803c2
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 4929588457
noncomputable def c1151tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ad637db1b16b58df6c6c000a37db1b0ab58136c6c5ad604db1b00558df6c6c5e2a000e4f178a80009242e2a000e4f2b22800018000000000600a628000180000a0000c300558136c6c
noncomputable def c1151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1569b6d784ab5a6db5e15af001beb6405c006fad92af001beb64002a6db5e12af00026b640530003795c564000de540003edb281c5640000a040000003281c56400012356bc0009ad9
noncomputable def c1151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22280143489) c1151tll c1151tlr
noncomputable def c1151trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2e2a01bd92978a806f64a2e2a0025928b88006fb325e2001becc978a800964a5e200026cc8002806f61a2e200026cc8ab5bedb5e1000afb6d784055bedb5e15ad6fb6d784008006fb32
noncomputable def c1151trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xabc0dec8575af037b215d6bc012c857017004b215cabc012c857017037b215c05c0df6dc32af037db70d6bc0136dc3017004db70cabc0136dc3000037db70d6bc0df6dc3
noncomputable def c1151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14600215) c1151trl c1151trr
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560590267873) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6fb013600de00240018000), (unpackWindows 12 3 5 0x5af055e005c2f152e2b8ac96b5956b015602980028000), c1151t⟩
theorem c1151tll_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tll.values = true := by
  decide +kernel
theorem c1151tlr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tlr.values = true := by
  decide +kernel
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22280143489) c1151tll c1151tlr (by decide +kernel) c1151tll_closed c1151tlr_closed
theorem c1151trl_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151trl.values = true := by
  decide +kernel
theorem c1151trr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151trr.values = true := by
  decide +kernel
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14600215) c1151trl c1151trr (by decide +kernel) c1151trl_closed c1151trr_closed
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560590267873) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 4993588457
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc0f0f00f0833c200ccc00f1303f4300c000c33030300c40cc2
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 5057588457
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc0f0f033cc0fc203ccc03f300f0800f1303f4300c000c33030300c433c2
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 2) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 5185588457
noncomputable def c1154tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3303cc30300cc33303f0cfc00f000c0c30c3c000c
noncomputable def c1154tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73f13fc7ff103c70f1ff30031c0c43f1
noncomputable def c1154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1154tll c1154tlr
noncomputable def c1154trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc2ff0bcc20f0b3c2030b0c2c3f43fdcff4cc2
noncomputable def c1154trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f3c30c3f30f030f0c3cc0cf03fc0c3c3
noncomputable def c1154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1154trl c1154trr
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1154t⟩
theorem c1154tll_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tll.values = true := by
  decide +kernel
theorem c1154tlr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tlr.values = true := by
  decide +kernel
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1154tll c1154tlr (by decide +kernel) c1154tll_closed c1154tlr_closed
theorem c1154trl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154trl.values = true := by
  decide +kernel
theorem c1154trr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154trr.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1154trl c1154trr (by decide +kernel) c1154trl_closed c1154trr_closed
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 5249588457
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd00f43f1cfc703d03c4fccc0c4c0c00c0c3033330f1
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30f030f3033c0c3c33f083c2cf0b0c2cff40c23308303
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 5377588457
noncomputable def c1156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f08003c3f43c2cf080f1c3c4c0c00c0c30c0c40fd
noncomputable def c1156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c00f0c3f30fc30c3c3cc0cf03030f3c3
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1156t⟩
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tl.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156tr.values = true := by
  decide +kernel
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 5505588457
noncomputable def c1157tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2acc37d33016b30df4cc0000037d3300ab30134cc05acc04d33000530df4cc059ae000e4f166b800092429ae000e4f2f22800018000000000600a628000180000a0000c300530134cc0
noncomputable def c1157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x35e4000de54002a69959935e4000123400000032810000fa64a040530003795014c0000a04ab58df43645ad637d0d900028df43642ad604d0d916b58134364015637d0d90d790000281
noncomputable def c1157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22952493924) c1157tll c1157tlr
noncomputable def c1157trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x29ae002592966b800964a5acc01bef44053006fbd12acc01bef44002806f61a2acc0026f44ab5be995995ad6fa65664002be995992ad69a656656b5a6995990156fa656656b30009bd1
noncomputable def c1157trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xab30dec85f5acc37b217d6b3012c85f014c04b217cab3012c85f014c37b217c008006fa3329a001be8cca680009a3359ae01bd9280000dec81759a000268cd668006fa33
noncomputable def c1157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 716052035146) c1157trl c1157trr
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22991705497) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6fa013400de00240018000), (unpackWindows 11 3 5 0xb35ca6b9af25ad655ac055ad662acc02980028000), c1157t⟩
theorem c1157tll_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tll.values = true := by
  decide +kernel
theorem c1157tlr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tlr.values = true := by
  decide +kernel
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22952493924) c1157tll c1157tlr (by decide +kernel) c1157tll_closed c1157tlr_closed
theorem c1157trl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trl.values = true := by
  decide +kernel
theorem c1157trr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trr.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 716052035146) c1157trl c1157trr (by decide +kernel) c1157trl_closed c1157trr_closed
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22991705497) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 5569588457
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c031030c40f310cfc03ff0000c330300fcc0300c
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f03c0c03c303f0c33c2033f40ffd00f080fc2
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 2) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 5633588457
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cc400f10f030c031330c733f0cffc33c30000c33030cfcc0300c
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc303c3c00030300c03c303c0833c2333f4cffd000083fc2
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 2) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 5697588457
noncomputable def c1160tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1160tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f733d03f73f1ccc40f1c3c703d
noncomputable def c1160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1160tll c1160tlr
noncomputable def c1160trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00f3c2cff4cc20f08fc2
noncomputable def c1160trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3c3c3cc0cf03030c00f
noncomputable def c1160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1160trl c1160trr
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1160t⟩
theorem c1160tll_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tll.values = true := by
  decide +kernel
theorem c1160tlr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tlr.values = true := by
  decide +kernel
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1160tll c1160tlr (by decide +kernel) c1160tll_closed c1160tlr_closed
theorem c1160trl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160trl.values = true := by
  decide +kernel
theorem c1160trr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160trr.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1160trl c1160trr (by decide +kernel) c1160trl_closed c1160trr_closed
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 5825588457
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f003cc30c20cf0803f3300f4c031003c4300c000c330300c330c0fd
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 6017588457
noncomputable def c1162tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f080fdc3f43c2c0c40f100c0c3030330f1
noncomputable def c1162tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccf33fccc0f3f0cc33300cf03330cf333
noncomputable def c1162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c1162tll c1162tlr
noncomputable def c1162trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f00f303fc0f3fcfff3f3cc3f3cfcc00f
noncomputable def c1162trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf3c3ff0f033fccf
noncomputable def c1162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13071) c1162trl c1162trr
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1162t⟩
theorem c1162tll_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tll.values = true := by
  decide +kernel
theorem c1162tlr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tlr.values = true := by
  decide +kernel
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c1162tll c1162tlr (by decide +kernel) c1162tll_closed c1162tlr_closed
theorem c1162trl_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162trl.values = true := by
  decide +kernel
theorem c1162trr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162trr.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13071) c1162trl c1162trr (by decide +kernel) c1162trl_closed c1162trr_closed
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 6145588457
noncomputable def c1163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43fcc300c4300c000c3303003fc033cc
noncomputable def c1163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c03f303fcc33c2303f4c3fd33ff43fc2
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1163t⟩
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tl.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tr.values = true := by
  decide +kernel
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 6209588457
noncomputable def c1164t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303c3c0ff1303f433c20cf30c031000c330300c03000f1
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1164t⟩
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 2) c1164t.values = true := by
  decide +kernel
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 6273588457
noncomputable def c1165t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc0f0f03ccc0fc200ccc03f30330800f1303f4300c000c33030300c433c2
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1165t⟩
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 2) c1165t.values = true := by
  decide +kernel
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 6337588457
noncomputable def c1166tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1166tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff703d03c70f1cfc733d
noncomputable def c1166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1166tll c1166tlr
noncomputable def c1166trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccf3303cf0f300cc3330f0b3c23f0b333
noncomputable def c1166trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c30fcfccff3003f30f
noncomputable def c1166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1166trl c1166trr
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1166t⟩
theorem c1166tll_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tll.values = true := by
  decide +kernel
theorem c1166tlr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tlr.values = true := by
  decide +kernel
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1166tll c1166tlr (by decide +kernel) c1166tll_closed c1166tlr_closed
theorem c1166trl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166trl.values = true := by
  decide +kernel
theorem c1166trr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166trr.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1166trl c1166trr (by decide +kernel) c1166trl_closed c1166trr_closed
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 7681588457
noncomputable def c1167tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cccfc33ff00c0333c30000c33030030c33f30
noncomputable def c1167tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f33ff433c20ff08c0fd330c4cf31003c4ccfd
noncomputable def c1167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1167tl c1167tr
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1167t⟩
theorem c1167tl_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tl.values = true := by
  decide +kernel
theorem c1167tr_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167tr.values = true := by
  decide +kernel
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 2) c1167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1167tl c1167tr (by decide +kernel) c1167tl_closed c1167tr_closed
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 9025588457
noncomputable def c1168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c433cc300c403f0000c330300fcc0300c
noncomputable def c1168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c33c203c0cccfd03fc4c0fd033f403c2
noncomputable def c1168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1168tl c1168tr
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1168t⟩
theorem c1168tl_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tl.values = true := by
  decide +kernel
theorem c1168tr_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168tr.values = true := by
  decide +kernel
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 2) c1168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1168tl c1168tr (by decide +kernel) c1168tl_closed c1168tr_closed
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 9089588457
noncomputable def c1169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100fc43ccc300c40c310fcc0300c000c330300ccc030cc
noncomputable def c1169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c03c20cf080f03033f430c230cf4cf3d303f43cc2
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1169t⟩
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tl.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169tr.values = true := by
  decide +kernel
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 2) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 9153588457
noncomputable def c1170t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303c3c03c2303f40cfd0cf08c031030c43f30000c330300c03000f1
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1170t⟩
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 2) c1170t.values = true := by
  decide +kernel
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 9217588457
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4c0fd00cc4c031030c40f310ffc03cf00cfc03f30000c330300c3c0300c
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3c00cf03f0c0f0f0333c0fc203c0c03c200ff40ffd0cf0803c3
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 9345588457
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c40c31cffc0300c0f0303f30cfcc00c30000c33030cf0c333f0
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0303c3c03c20cf083fc2033f4ccfd33cc400f1303f4cffd
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 2) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 9409588457
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303c3c03c2303f40cfd0cf08c031030c43f30000c330300c03000f1
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 9473588457
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc3133cc4c0310c0303c0c030c73f30ccfc33c30000c330300fcc33ff0
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c0f0f0cf083fc20000c000203008ccfd303f40cfd33ff403c2
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 9537588457
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c4cc310c0303c0c300c73f30ccfc33c30000c330300fcc33ff0
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c0f0f0ff0800030300ccffd00f080cfd003c4c0fd333f433c2
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 9665588457
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c4300c300c433f0000c330300fcc03ff0
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c0fc203ccc03c2303f40cfd03ff433c2
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 2) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 9729588457
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb78bbb2334fc6f1bb8027317769100028e2eec8cd3f1736ee334f8071bb800000000600aa28000180000a000143334fb6f1bb8
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35d2da500011776254004bbb1c990012e96f26400045d22810273174a9b005500002810000000ca040550003895
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42066586220) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bb13024e68e6de3f539a0e378fd4e6978de3f539a0e2e6f54e68e6bbf2539a0e2efc94e6978bbf2539a5e2e6f5
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4de2e96700012d9920c0000e2e9170012e6ba59c09cc6f1752000a01c5ca809cc5cd7520272dbc5d480007626483
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61190914) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73215397) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x45dd74b778dc71bb9b78ba4d749dd8c6f16de201c6f170e2e735d17340018000), (unpackWindows 6 3 5 0x9ca734015400240028000), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42066586220) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61190914) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 2) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73215397) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 9793588457
noncomputable def c1178t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3303c3c03c2303f40cfd0cf08c031030c43f30000c330300c03000f1
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1178t⟩
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  decide +kernel
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 9985588457
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c403f10f330c031030c40cf00c0303330000c330300fcc030cc
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c03c20cf080f33033f430c230cf4cf3d303f43cc2
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 10113588457
noncomputable def c1180t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c033303ccc03c2033f40cc20cf0800f1300c40c310fcc00030cc0c033300c030c0fd
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1180t⟩
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  decide +kernel
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 10177588457
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c03f303fcc0f3300f0833c2033ccc0fd030c400f10c0300030cc0c03f30300c40cfd
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 10305588457
noncomputable def c1182tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c73ff00c0303c0ccf0c33f30000c33030030c333f0
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c33c20ff080003333f4cffd33cc400f1303f40c02
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1182t⟩
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 10369588457
noncomputable def c1183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc703dccf70f10cc733103c43f1
noncomputable def c1183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1183tll c1183tlr
noncomputable def c1183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc233083c2cf0b0020ff73fd0008c02
noncomputable def c1183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f003f00f0c3f303c00cc030c0cf03
noncomputable def c1183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1183trl c1183trr
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1183t⟩
theorem c1183tll_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tll.values = true := by
  decide +kernel
theorem c1183tlr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tlr.values = true := by
  decide +kernel
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1183tll c1183tlr (by decide +kernel) c1183tll_closed c1183tlr_closed
theorem c1183trl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183trl.values = true := by
  decide +kernel
theorem c1183trr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183trr.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1183trl c1183trr (by decide +kernel) c1183trl_closed c1183trr_closed
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 10433588457
noncomputable def c1184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff703d03c70f1cfc733d
noncomputable def c1184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1184tll c1184tlr
noncomputable def c1184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc20f0b3c2cc080c2c008c020c0b0c2
noncomputable def c1184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f003f00f0c3f303c00cc030c0cf03
noncomputable def c1184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1184trl c1184trr
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1184t⟩
theorem c1184tll_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tll.values = true := by
  decide +kernel
theorem c1184tlr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tlr.values = true := by
  decide +kernel
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1184tll c1184tlr (by decide +kernel) c1184tll_closed c1184tlr_closed
theorem c1184trl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trl.values = true := by
  decide +kernel
theorem c1184trr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trr.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1184trl c1184trr (by decide +kernel) c1184trl_closed c1184trr_closed
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 10497588457
noncomputable def c1185tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1185tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0083fdcff4002ccf40fdc3c73f1c0f70fd
noncomputable def c1185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1185tll c1185tlr
noncomputable def c1185trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cc0c003c00cc030f0b3c20c0b3023308fc2
noncomputable def c1185trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c30fcc3c0cfcf0c00f030f0c30f0f00f
noncomputable def c1185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1185trl c1185trr
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1185t⟩
theorem c1185tll_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tll.values = true := by
  decide +kernel
theorem c1185tlr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tlr.values = true := by
  decide +kernel
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1185tll c1185tlr (by decide +kernel) c1185tll_closed c1185tlr_closed
theorem c1185trl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185trl.values = true := by
  decide +kernel
theorem c1185trr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185trr.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1185trl c1185trr (by decide +kernel) c1185trl_closed c1185trr_closed
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 10625588457
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4300c0f030c031cfcc333f0000c33030cf0c33ff0
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0cf083fc20000ccffd003c4c0fd333f40c02
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 2) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 10689588457
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c40c310f0333ff00c0300031cfcc33c300fcc33030000c030300f0c333f0
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f0f0ff0803c20cf08000333ff40cfd333f400fd33cc400f1303f40c02
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 10753588457
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4300c0f030c031cfcc333f0000c33030cf0c33ff0
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c33c20ff08000333ff40002003c4c0fd333f40c02
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 10817588457
noncomputable def c1189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f733d03f73f1ccc40f1c3c703d
noncomputable def c1189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1189tll c1189tlr
noncomputable def c1189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0b3c23f08c02cff4002c008cc2
noncomputable def c1189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3cf03300c303cc0c00f
noncomputable def c1189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1189trl c1189trr
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1189t⟩
theorem c1189tll_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tll.values = true := by
  decide +kernel
theorem c1189tlr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tlr.values = true := by
  decide +kernel
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1189tll c1189tlr (by decide +kernel) c1189tll_closed c1189tlr_closed
theorem c1189trl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189trl.values = true := by
  decide +kernel
theorem c1189trr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189trr.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1189trl c1189trr (by decide +kernel) c1189trl_closed c1189trr_closed
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 10945588457
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c4cc310c0303ff0cffc03c0c0cfc33c30cfcc33030000c030300f0c333f0
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc0f0f0ff0833c203f080033030080ffd33ff4c0fd003c400fd333f403c2
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 11073588457
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cc400f10f030c031330c733f0cffc33c30000c33030cfcc0300c
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03c3c33c20ff0800330c0080c02333f4cffd000083c02
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 11265588457
noncomputable def c1192tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f0003c330f0cf3c33330000c33030cf0c33f30
noncomputable def c1192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4cc3130cc43ccc0c0303c0c0c330c031
noncomputable def c1192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1192tll c1192tlr
noncomputable def c1192trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff4c0fd333f4c33d00fc4c03d330f4cf3d
noncomputable def c1192trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c003300c3c33c20300830c20f3083fc2
noncomputable def c1192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1192trl c1192trr
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1192t⟩
theorem c1192tll_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tll.values = true := by
  decide +kernel
theorem c1192tlr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tlr.values = true := by
  decide +kernel
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1192tll c1192tlr (by decide +kernel) c1192tll_closed c1192tlr_closed
theorem c1192trl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trl.values = true := by
  decide +kernel
theorem c1192trr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trr.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1192trl c1192trr (by decide +kernel) c1192trl_closed c1192trr_closed
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 11329588457
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4300c0f030c031cfcc333f0000c33030cf0c33ff0
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0cf083fc2000cccffd003c4c0fd333f40c02
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 11393588457
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33303c3c3fc20330833c2000cccffd03008ccfd003c4c0fd30ff400c2
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 11457588457
noncomputable def c1195tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc40f13330fccc0c4ff03030f3000c0c3033c0f0c
noncomputable def c1195tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302000b002300b0fd0ff733dcfc703d03f73fd
noncomputable def c1195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1195tll c1195tlr
noncomputable def c1195trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f30ccf3333ccc033c0cf3c233083c23f08c33
noncomputable def c1195trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf003f00f0fcf3f33fcc30f
noncomputable def c1195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1195trl c1195trr
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1195t⟩
theorem c1195tll_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tll.values = true := by
  decide +kernel
theorem c1195tlr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tlr.values = true := by
  decide +kernel
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1195tll c1195tlr (by decide +kernel) c1195tll_closed c1195tlr_closed
theorem c1195trl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195trl.values = true := by
  decide +kernel
theorem c1195trr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195trr.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1195trl c1195trr (by decide +kernel) c1195trl_closed c1195trr_closed
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 11585588457
noncomputable def c1196tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3033c0ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c1196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1f3c70f133c43f1ccc7fccc0c7cccfc30ccc3f300f1
noncomputable def c1196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c1196tll c1196tlr
noncomputable def c1196trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0033f083c2cf0bfc233083fdcff40fdc0f733dc3f7cc2
noncomputable def c1196trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f303fc0fcc3ff03003f303f00c3033c0f00f
noncomputable def c1196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1196trl c1196trr
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1196t⟩
theorem c1196tll_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tll.values = true := by
  decide +kernel
theorem c1196tlr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tlr.values = true := by
  decide +kernel
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c1196tll c1196tlr (by decide +kernel) c1196tll_closed c1196tlr_closed
theorem c1196trl_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trl.values = true := by
  decide +kernel
theorem c1196trr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196trr.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1196trl c1196trr (by decide +kernel) c1196trl_closed c1196trr_closed
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 11649588457
noncomputable def c1197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c1197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc733100c70310cc40f1
noncomputable def c1197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1197tll c1197tlr
noncomputable def c1197trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf08cc20f083fdccf40fdc3f73fd
noncomputable def c1197trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cf030c3c303000f003300f303
noncomputable def c1197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1197trl c1197trr
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1197t⟩
theorem c1197tll_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tll.values = true := by
  decide +kernel
theorem c1197tlr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tlr.values = true := by
  decide +kernel
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1197tll c1197tlr (by decide +kernel) c1197tll_closed c1197tlr_closed
theorem c1197trl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197trl.values = true := by
  decide +kernel
theorem c1197trr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197trr.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1197trl c1197trr (by decide +kernel) c1197trl_closed c1197trr_closed
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 11713588457
noncomputable def c1198tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1198tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdccf40fdc3f73f1ccc40f1c3c703d
noncomputable def c1198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1198tll c1198tlr
noncomputable def c1198trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2c308cc20f0b302000b0020c080c2
noncomputable def c1198trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cf030c3c303000f003300f303
noncomputable def c1198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1198trl c1198trr
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1198t⟩
theorem c1198tll_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tll.values = true := by
  decide +kernel
theorem c1198tlr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tlr.values = true := by
  decide +kernel
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1198tll c1198tlr (by decide +kernel) c1198tll_closed c1198tlr_closed
theorem c1198trl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198trl.values = true := by
  decide +kernel
theorem c1198trr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198trr.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1198trl c1198trr (by decide +kernel) c1198trl_closed c1198trr_closed
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 11777588457
noncomputable def c1199tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1199tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdccf40fdc3f73f1ccc40f1c3c703d
noncomputable def c1199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1199tll c1199tlr
noncomputable def c1199trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3303c00cc030c0cfc233083c2cf08003
noncomputable def c1199trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c3f30f033f3c3030f0c30f0c00f
noncomputable def c1199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1199trl c1199trr
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1199t⟩
theorem c1199tll_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tll.values = true := by
  decide +kernel
theorem c1199tlr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tlr.values = true := by
  decide +kernel
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1199tll c1199tlr (by decide +kernel) c1199tll_closed c1199tlr_closed
theorem c1199trl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199trl.values = true := by
  decide +kernel
theorem c1199trr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199trr.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1199trl c1199trr (by decide +kernel) c1199trl_closed c1199trr_closed
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 11905588457
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc031cffc0300c0f0333f30000c33030cf0c333f0
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0cf083fc20300cccfd33cc400f1303f4cffd
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 11969588457
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c40c310f0333ff00c0300031cfcc33c300fcc33030000c030300f0c333f0
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303c3c3fc200f0833c20300c0cfd333f400fd33cc400f1303f4cffd
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 12033588457
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c4300c0f030c031cfcc333f0000c33030cf0c33ff0
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3fc20000c0c0333ff40002003c4c0fd333f433c2
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 12097588457
noncomputable def c1203tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0c3c30cf000c0c303cc0ff0
noncomputable def c1203tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f703dccf70f1c0c733103c73f1
noncomputable def c1203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1203tll c1203tlr
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3cf030c0f303003f0033f080030f083fdcff4cc2cf08c03
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1203t⟩
theorem c1203tll_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tll.values = true := by
  decide +kernel
theorem c1203tlr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tlr.values = true := by
  decide +kernel
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1203tll c1203tlr (by decide +kernel) c1203tll_closed c1203tlr_closed
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 12225588457
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4300c300c433f0000c330300fcc03ff0
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c0c3303ccc33c2033f40ffd00f080fc2
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 12353588457
noncomputable def c1205tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1205tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0fd0ff73fdc0f733d03c70f1cfc40fd
noncomputable def c1205tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1205tll c1205tlr
noncomputable def c1205trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccfc2ff08033f3083c23c0bf02330b3c2
noncomputable def c1205trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f303c30fcc3c00f0ccf3333ccf00f
noncomputable def c1205tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1205trl c1205trr
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1205t⟩
theorem c1205tll_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tll.values = true := by
  decide +kernel
theorem c1205tlr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tlr.values = true := by
  decide +kernel
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1205tll c1205tlr (by decide +kernel) c1205tll_closed c1205tlr_closed
theorem c1205trl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205trl.values = true := by
  decide +kernel
theorem c1205trr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205trr.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1205trl c1205trr (by decide +kernel) c1205trl_closed c1205trr_closed
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 12417588457
noncomputable def c1206tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc40f13330fccc0c4ff03030f3000c0c3033c0f0c
noncomputable def c1206tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b3fd330bcc203f70fdcfc703dccf43fd
noncomputable def c1206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1206tll c1206tlr
noncomputable def c1206trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cf3333ccff3330cfc33ff08033c0cc333
noncomputable def c1206trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3f30f3c3ff0f303fc0fffcc00fc03c30f
noncomputable def c1206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1206trl c1206trr
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1206t⟩
theorem c1206tll_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tll.values = true := by
  decide +kernel
theorem c1206tlr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tlr.values = true := by
  decide +kernel
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1206tll c1206tlr (by decide +kernel) c1206tll_closed c1206tlr_closed
theorem c1206trl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206trl.values = true := by
  decide +kernel
theorem c1206trr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206trr.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1206trl c1206trr (by decide +kernel) c1206trl_closed c1206trr_closed
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 12545588457
noncomputable def c1207tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c000f0cc3c33330000c33030cf0c33f30
noncomputable def c1207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc4c031330c430cccffc0300c0f0303ccc
noncomputable def c1207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1207tll c1207tlr
noncomputable def c1207trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f4cf3d303f4cc3d003c403f1300f4c33d
noncomputable def c1207trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c0c3300c3c33c233ff430c20f3083fc2
noncomputable def c1207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1207trl c1207trr
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1207t⟩
theorem c1207tll_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tll.values = true := by
  decide +kernel
theorem c1207tlr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tlr.values = true := by
  decide +kernel
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1207tll c1207tlr (by decide +kernel) c1207tll_closed c1207tlr_closed
theorem c1207trl_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207trl.values = true := by
  decide +kernel
theorem c1207trr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207trr.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1207trl c1207trr (by decide +kernel) c1207trl_closed c1207trr_closed
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 12609588457
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc031cffc0300c0f0333f30000c33030cf0c333f0
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0cf083fc2030ccccfd33cc400f1303f4cffd
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 12673588457
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c4300cccfc33ff00f0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33303c3c3fc20330833c2030ccc3fd33ff4c0fd33cc400f1333f400c2
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 12737588457
noncomputable def c1210tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1210tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330b0fd0ff73fdc0f733d03c70f1cfc40fd
noncomputable def c1210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1210tll c1210tlr
noncomputable def c1210trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf3333ccc0f3c0ccc33cf08fc200cc333
noncomputable def c1210trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c30f0fcf3f33fcf30f
noncomputable def c1210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1210trl c1210trr
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1210t⟩
theorem c1210tll_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tll.values = true := by
  decide +kernel
theorem c1210tlr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tlr.values = true := by
  decide +kernel
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1210tll c1210tlr (by decide +kernel) c1210tll_closed c1210tlr_closed
theorem c1210trl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210trl.values = true := by
  decide +kernel
theorem c1210trr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210trr.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1210trl c1210trr (by decide +kernel) c1210trl_closed c1210trr_closed
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 14145588457
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4300c0cf303fcc0cfc00ff0000c3303000fc03ff0
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0fc20ff080f0303ff4cffd03fc4c0fd30ff433c2
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 14209588457
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f1c0f70f1c0c40f10fc4c0c3330cf000c0c303fc0fcc
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f0c0f3033c0c3c2cf0b3fdc3f43fd3308fc2
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 14273588457
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ff40f1c3c40fd3fc0c0c00c0c3033c3031
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff3033c0c33fcf08fc2030b0c20f08303
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 14337588457
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fdc0f40f1c3c40fd3f30c0c3330cf000c0c303fc3031
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffccfc0ff00fc3c3cf0c33f030f3033c0cfc20f0b3c20c0f0c3
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part144
