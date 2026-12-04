import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c1203M : Machine 4 := unpackMachine4 1164317547
noncomputable def c1203tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280eb7e42b28001ed424ca0007b50cb28001ed4000024eb7940000000040000045271000000002de500560007b50
noncomputable def c1203tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d6f89500009388a04000016f281000075bca0739600eb7e4d49803adf90b9600eb7e4965803adf900000002281
noncomputable def c1203tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23086413796) c1203tlll c1203tllr
noncomputable def c1203tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x352600f6cd1ce7275bf2c400280f6cb1015803db344b9c9d6fcb1a6a475bf2c405c9d6fcb1d4b275bf2c659c9d6fcb1
noncomputable def c1203tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b280002878002800058a000b149d62994a0000382965803db34739600f6cd12b280000e080003e29382
noncomputable def c1203tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796180573393) c1203tlrl c1203tlrr
noncomputable def c1203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 701955249) c1203tll c1203tlr
noncomputable def c1203trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb960007a2e015800028b80560007a2ed498001e8bb2ca3e29a1ecb280002878aca3e29a1e9328f8a687994a2df1d26
noncomputable def c1203trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa03ad8fb3964527a2e000a002d8f8b964527a2ece58001e8b80564527a2ed499149e8ba5964527a2e
noncomputable def c1203trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2582885988910) c1203trll c1203trlr
noncomputable def c1203trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x352ca4eb63e000a93ad8fa9a924eb63e017293ad8fa59c80eb63e017203ad8fb52c80eb63e2e7203ad8fb39c80eb63e
noncomputable def c1203trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb7c520e4cc80075dacb32001d76805c80075da967293ad8fb39ca4eb63ea53475be518acc80075da
noncomputable def c1203trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797963105854) c1203trrl c1203trrr
noncomputable def c1203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2862865102398) c1203trl c1203trr
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2528125127198) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2df13ade93ac075800b7c53149c0038000), (unpackWindows 18 3 5 0x294d673996725ce752c80b9652996524ca1594a6a59cb2596172cd49802b00028000), c1203t⟩
theorem c1203tlll_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tlll.values = true := by
  decide +kernel
theorem c1203tllr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tllr.values = true := by
  decide +kernel
theorem c1203tll_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23086413796) c1203tlll c1203tllr (by decide +kernel) c1203tlll_closed c1203tllr_closed
theorem c1203tlrl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tlrl.values = true := by
  decide +kernel
theorem c1203tlrr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tlrr.values = true := by
  decide +kernel
theorem c1203tlr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796180573393) c1203tlrl c1203tlrr (by decide +kernel) c1203tlrl_closed c1203tlrr_closed
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 701955249) c1203tll c1203tlr (by decide +kernel) c1203tll_closed c1203tlr_closed
theorem c1203trll_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trll.values = true := by
  decide +kernel
theorem c1203trlr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trlr.values = true := by
  decide +kernel
theorem c1203trl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2582885988910) c1203trll c1203trlr (by decide +kernel) c1203trll_closed c1203trlr_closed
theorem c1203trrl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trrl.values = true := by
  decide +kernel
theorem c1203trrr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trrr.values = true := by
  decide +kernel
theorem c1203trr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797963105854) c1203trrl c1203trrr (by decide +kernel) c1203trrl_closed c1203trrr_closed
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2862865102398) c1203trl c1203trr (by decide +kernel) c1203trl_closed c1203trr_closed
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2528125127198) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 1228317547
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3380ff33c3cb00320c0c8c00e00fc400310ccc400fc00000c0c00cff00ffd
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 1295365547
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccec03cc323fc7ff1333b0310fc70fc00000fc00c73f1
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 2575365547
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccec03cc323fc7ff1333b0310fc70fc00000fc00c73f1
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 3855381547
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003cf0f20c33b003200f340fcd0c0c8000d0ccc403f10cff000003030000fc000c400cd
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 2) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 3855413547
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3100fc40c310fff000310ccc400fc033f0c0c0000000f0033f0033fc
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00f33c3c30cec3fc8fff20f338fcf2c0fc83f32c00c830323c3c8f3f2
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 3855453547
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ce3003c303203ff700323c3c800310ccc400fc00000c0c00cff003f1
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 3855461547
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f1fc0f40031fc0c433313c3f3f0fc00000c0c0003f033fc
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce3003c3032fc0c8f0f2fcff40ffdfc3f433fd3cff70032
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 5199365547
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00f333bff130cbccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 5263365547
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00f333bff130cbccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 5327365547
noncomputable def c1213tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc703fc30ff3c3fc003f300fc0000000c0c030003fc
noncomputable def c1213tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc4c3f1f0fc40ff1f0cc403f100cc7033130cc703f1
noncomputable def c1213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1213tll c1213tlr
noncomputable def c1213trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33830320c3cb30f23ffc7fff1f3fc43ff1cffc40032
noncomputable def c1213trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033f000f3003cc0cffcf3800030cf3b33ce3cf3b0003
noncomputable def c1213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c1213trl c1213trr
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1213t⟩
theorem c1213tll_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tll.values = true := by
  decide +kernel
theorem c1213tlr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tlr.values = true := by
  decide +kernel
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c1213tll c1213tlr (by decide +kernel) c1213tll_closed c1213tlr_closed
theorem c1213trl_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213trl.values = true := by
  decide +kernel
theorem c1213trr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213trr.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c1213trl c1213trr (by decide +kernel) c1213trl_closed c1213trr_closed
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 5583365547
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00f333bff130cbccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 5967365547
noncomputable def c1215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf00f333bff130cbccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1215t⟩
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  decide +kernel
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 7695373547
noncomputable def c1216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0034c3233380310000c0003f03f1
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  decide +kernel
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 7695381547
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0034c3233380310000c0003f03f1
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 7695389547
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd00c80310cc43f103000fc0000c003c003fc
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf3fc8cce0cc8f3233c8fce
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 7695413547
noncomputable def c1219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0034c3233380310000c0003f03f1
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  decide +kernel
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 7695421547
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0034c3233380310000c0003f03f1
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 7695429547
noncomputable def c1221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340310cc43f103000fc0000c003c003fc
noncomputable def c1221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf3fc8cce30c8f3233c8fce
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  decide +kernel
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 7695453547
noncomputable def c1222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00f4c3233380310000c0003f03f1
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  decide +kernel
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 7695461547
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f100f403130c7c3103f0cfc0000c00f003cfc
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc32f0c8cce0ff4ffdf0f4cfdf3f7ffd
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 7695469547
noncomputable def c1224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00f4c3233380310000c0003f03f1
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1224t⟩
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  decide +kernel
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 7695493547
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40310cc43f103000fc0000c003c003fc
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33ccce3cc8cf23fc8fce
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 7695509547
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40310cc43f10f000fc0000c003c003fc
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf3fc8cce3cc80f233c8fce
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 8975373547
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec03c3cd30cbc3200c4c3100000fc33f03f1
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 8975381547
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccec03cc3203343cdf0c8c310fc4cfc00000fc00c400d
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 8975389547
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03c0ce30cbc323338c310fc4cfc00000fc00c43cd
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 8975397547
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34c320cc4f310fc4ffc00c4cfc00000fc0ff0c31
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cfffc8cce33cbcf23fc8fce
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 8975413547
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd30c8c313cc43f133f0ffc000030003f0031
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfffc8cce3ccbf32f3c8fce
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 8975421547
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10f34c310cc4f310ff0ffc00000fc33f0031
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cfcec03f0cf3fcbff2f0c8cf2f3c8cce
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 8975429547
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd30c8f3130c43310fc43fc3ff00fc00000c033f0031
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f3338fcecc3fcf23fcbf320cc8f3233cbff2
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 8975453547
noncomputable def c1234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec03c3fd30cbc3200c4c3100000fc33f03f1
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1234t⟩
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  decide +kernel
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 8975461547
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d30c7c310fc7cfc00000fc33f0031
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fc32333bffdf3f43fd3ff4c32
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 8975469547
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec03c3fd30cbc3200c4c3100000fc33f03f1
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 8975493547
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf310fc403130c433133f03fc00003c003f0ffc
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3ccce3f3b00ff3c8ff230cbc3233cbff2
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 8975501547
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30c4f310fc4ffc00000fc33f0031
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cccef0cbcf2ffc8fce
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 8975509547
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc43fd30c43313cc43fc3ff00fc00003c033f0031
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3ccce3f3b00f0fc8ff2f0c8cf2f3cbff2
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 10255365547
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f30c8cce00c400003f03f1
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 11663365547
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300fc03333bff130cbccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 12047365547
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c83f100c8c320ff003100000c003f0331
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3cf03c03f30f000cc030038cce3f38303
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 12559365547
noncomputable def c1243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce30cc3f100000fc00c4c32
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1243t⟩
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  decide +kernel
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 12687365547
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c8ff230c8f3203c80310cc40fc00003c00ff03f1
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f00f0c3f30f30ccf333338fce00cc00f
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 14095373547
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef33b00dffc400d30cb3f1c0c43f1c3f000030000fc00c4ff1
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 14095381547
noncomputable def c1246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef33b00dffc400d30cb3f1c0c43f1c3f000030000fc00c4ff1
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1246t⟩
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  decide +kernel
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 14095413547
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ce300fc000d300343032003f00031000003000cc00003f1
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 14095421547
noncomputable def c1248tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff0ffcf3f30fc33f03fc3cf0fc030f0f000000c0033000fc
noncomputable def c1248tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100373f1fcc43f13fc4331ccc4c3100c7031f0c4f31
noncomputable def c1248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1248tll c1248tlr
noncomputable def c1248trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc323f343cdcf37fcd0334f0dfc3430d3037c0dcc370cd
noncomputable def c1248trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f3f3bfceccffff2333bcf2fcc8cf23fcbcce
noncomputable def c1248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1248trl c1248trr
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1248t⟩
theorem c1248tll_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tll.values = true := by
  decide +kernel
theorem c1248tlr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tlr.values = true := by
  decide +kernel
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1248tll c1248tlr (by decide +kernel) c1248tll_closed c1248tlr_closed
theorem c1248trl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248trl.values = true := by
  decide +kernel
theorem c1248trr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248trr.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1248trl c1248trr (by decide +kernel) c1248trl_closed c1248trr_closed
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 14095429547
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f3003430320c3380031000033000003f003f1
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 14095453547
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef33b03dffc403d30cb3f1c0c43f1c3f000030000fc00c4ff1
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 14095461547
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc4c31f0c73f100c4cfcf3f00fc0000c00c3f3031
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccec0ffc32fff4c3233383fdcff4cfdc0f7c3df3f4ffd
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 14095469547
noncomputable def c1252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef33b03dffc403d30cb3f1c0c43f1c3f000030000fc00c4ff1
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1252t⟩
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  decide +kernel
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 14095493547
noncomputable def c1253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf00fcff033c03f00c3cf3030c03300f000000c0003003c0
noncomputable def c1253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f310fc7331c0c43313cc4ffcfff03fc33f3cfccff0031
noncomputable def c1253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1253tll c1253tlr
noncomputable def c1253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff40fdc3f73fd3cf433dccf403d3fc7ff1c0f7f3d
noncomputable def c1253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f3f3bfceccffff2333bcf23cc8cf23fcbcce
noncomputable def c1253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1253trl c1253trr
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1253t⟩
theorem c1253tll_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tll.values = true := by
  decide +kernel
theorem c1253tlr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tlr.values = true := by
  decide +kernel
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1253tll c1253tlr (by decide +kernel) c1253tll_closed c1253tlr_closed
theorem c1253trl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trl.values = true := by
  decide +kernel
theorem c1253trr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trr.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1253trl c1253trr (by decide +kernel) c1253trl_closed c1253trr_closed
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 14095509547
noncomputable def c1254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff03fccff30fc3cf00fc33f3fc0cf00fc033000003000f000f00c3c
noncomputable def c1254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d0cf733d00f4ff1ffc703d0fc4f31fcc433100c7031ccc73f1
noncomputable def c1254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1254tll c1254tlr
noncomputable def c1254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcb3f23fcbcf2c3c8cf20fc8f32fff4c32cff40fdc3f43fd3ff40f2
noncomputable def c1254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff03f0cfc0ffff3b3ce3f3bccec338cce0f3803f
noncomputable def c1254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1254trl c1254trr
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1254t⟩
theorem c1254tll_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tll.values = true := by
  decide +kernel
theorem c1254tlr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tlr.values = true := by
  decide +kernel
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1254tll c1254tlr (by decide +kernel) c1254tll_closed c1254tlr_closed
theorem c1254trl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254trl.values = true := by
  decide +kernel
theorem c1254trr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254trr.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1254trl c1254trr (by decide +kernel) c1254trl_closed c1254trr_closed
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 15375373547
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc703130c43f133f3cfc00000fcc3f0031
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffc32333bcce3f37fcdffc43cdcf34c32
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 15375381547
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff130c43f1cfc7cfc00c70fc00000fc33f3031
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec0fcc32f0c8ccecf34fcd03370cd0f37fcd
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 15375389547
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff130c43f1cfc7cfc00c70fc00000fc33f3031
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff0ce333bcce30cbc32cf34fcdff340ce
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 15375413547
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12d2810000e4b4a0400000022812aa6db25b10aa9800028100014708a0400051c9694000a76da8a0aa98007694000000004000005a8e10000000025a50002a5b6a28
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x154000269c0555a8e9a7000b47254d95389db64d254e296d9348002800048a000b6a39228055592db4d2aa6db522e405500edb4d54ca0000e080028009536
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57493269) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x96d8edb36d4b51d64b4076b6c9a39200240038000), (unpackWindows 4 3 5 0x2aa602a80028000), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57493269) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 15375421547
noncomputable def c1259tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4bca040029df37dc2b2a0000a040000002281000137cde500029d537dc00000000400aca800779400000025e50002cd537dc
noncomputable def c1259tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xacacd5353d000a77e2ec4aca800753d2b2a754d4f40029d58bb1000137c0a040002a6f8150000f9be054002cd58bb1
noncomputable def c1259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65467009) c1259tll c1259tlr
noncomputable def c1259trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb37cd8f8002800048a000a00258f80029df363e0158f9ab15405600efc552b2b37cd4f405600eac550158a9ab1559528000382
noncomputable def c1259trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x563e6facf01580002a9c05600efacf0158a9beb3c05bbe6a9e2000af9be70805b80ea9e2016ea9aa78805b80ef9e2
noncomputable def c1259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 715585986) c1259trl c1259trr
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741584352573) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4df33be7354cea9be6f54de03bdf352a6a01d400240038000), (unpackWindows 4 3 5 0x2b2a02b00028000), c1259t⟩
theorem c1259tll_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tll.values = true := by
  decide +kernel
theorem c1259tlr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tlr.values = true := by
  decide +kernel
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65467009) c1259tll c1259tlr (by decide +kernel) c1259tll_closed c1259tlr_closed
theorem c1259trl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259trl.values = true := by
  decide +kernel
theorem c1259trr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259trr.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 715585986) c1259trl c1259trr (by decide +kernel) c1259trl_closed c1259trr_closed
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741584352573) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 15375429547
noncomputable def c1260tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ea880002812aa2da4daf1ea8b6936bc2aa20000a04000000969400000000400aa880076947aa2001da500003693694
noncomputable def c1260tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7aa203b5f462f5526da452aa203b5f462f500eda45000004b4a04000526d281015403b6914055526da45
noncomputable def c1260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1260tll c1260tlr
noncomputable def c1260trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x545e001d4d8002cdb49aa545f36d26a80029db49aa7aa349b5f455128000382000a00012295179db49aa
noncomputable def c1260trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8bd536d233e2f51db48cf015536d233c05500008a7000ada4d4d9517b6935368bd4000227c0551db48cf
noncomputable def c1260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671126838) c1260trl c1260trr
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732512573393) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9b6876d1b49d26d01da00240038000), (unpackWindows 7 3 5 0xf544aa8aa2f8bd402a80028000), c1260t⟩
theorem c1260tll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tll.values = true := by
  decide +kernel
theorem c1260tlr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlr.values = true := by
  decide +kernel
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1260tll c1260tlr (by decide +kernel) c1260tll_closed c1260tlr_closed
theorem c1260trl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trl.values = true := by
  decide +kernel
theorem c1260trr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trr.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671126838) c1260trl c1260trr (by decide +kernel) c1260trl_closed c1260trr_closed
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732512573393) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 15375453547
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc703130c43f133f3cfc00000fcc3f0031
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffc32333bcce3ff7ffdffc43fdcff4c32
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 15375461547
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff130c7c310fc7cfc00c70fc00000fc33f3031
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33b03f30cbc32333b3fd3ff7cfdf0f4cfd0ff7ffd
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 15375469547
noncomputable def c1263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc703130c43f133f3cfc00000fcc3f0031
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffc32333bcce3ff7ffdffc43fdcff4c32
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1263t⟩
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 15375493547
noncomputable def c1264tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x64985346578c000054d195e3000585346578c001611d195e3084c665793449000051d195e3064984746578c0000095e4d11400000000b445000007932d11484c6400074450000000000200000025793080053190001d11414c7400074450531995e4d124
noncomputable def c1264tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x3192406e38564531d4657954d31925e563856400057958e13100001195e4c54958f00001b1d2563d195e553400004cb4450100001e4c21404000000b4450114c740000140592560006e33c0053257958dd21319000005010000000021404000079344501
noncomputable def c1264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 442375556391740) c1264tll c1264tlr
noncomputable def c1264trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1657932c28c745000007020001400002c28c6494657938584c65346525e40005465793853191400001c0a13191d1949790053001d195d453191d19497916131e4d19594584c007465652613001d19594014c7934656526131e4d1959453194d194979
noncomputable def c1264trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x984c0000196f16131195e655c984c465799576495a57933d1c014c95e4dd2f6495800073d1c014c4657994f31925e4d15a5992610006cc8e3192401d15a58016195e54c8e00015e4cb3118000595e4cc466498657953238014c00001d2f
noncomputable def c1264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21475019846) c1264trl c1264trr
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1425936770405) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x4d194746546578001b95e5657937934401d17932c000b0001c0000), (unpackWindows 12 3 6 0x64984016114c76131914c65925626130584c00530c649000140000), c1264t⟩
theorem c1264tll_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tll.values = true := by
  decide +kernel
theorem c1264tlr_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tlr.values = true := by
  decide +kernel
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 442375556391740) c1264tll c1264tlr (by decide +kernel) c1264tll_closed c1264tlr_closed
theorem c1264trl_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264trl.values = true := by
  decide +kernel
theorem c1264trr_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264trr.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21475019846) c1264trl c1264trr (by decide +kernel) c1264trl_closed c1264trr_closed
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1425936770405) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 15375501547
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f40fd3fc43f1cfc7ff1c0c7cfc00c70fc00000fc33f0c31
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffff3bcce3f3b03ff0cbffd30cb3fd33f43fd3ff4cce
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 15375509547
noncomputable def c1266tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0333c03cf03f3c030f03c3c00000003c0c0f0033c0
noncomputable def c1266tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f000fcc03f030fccff00ffc033f03cfc00ff03ffc0
noncomputable def c1266tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200640) c1266tllll c1266tlllr
noncomputable def c1266tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff3f3fc03ff30ffc0cff333fcc0ff0c3fcf0ff0f3fc
noncomputable def c1266tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf31c00c43031cc0c7fffc0fff33ffc3fff00031
noncomputable def c1266tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c1266tllrl c1266tllrr
noncomputable def c1266tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1266tlll c1266tllr
noncomputable def c1266tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc403f1c0fc4c3f1cfcc4ff3133cc7cf310fcc7ff31
noncomputable def c1266tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff10ffc73ff13ffc4cff1ccfc40ff1c3fc7cff1
noncomputable def c1266tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1266tlrll c1266tlrlr
noncomputable def c1266tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f73f3d3fcf7ff3d33cf7cf3dcc0f40f3dc3cf43f3d
noncomputable def c1266tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffdf0ff433fdccff703fd0f3f73cfd00ff4c3fd
noncomputable def c1266tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c1266tlrrl c1266tlrrr
noncomputable def c1266tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1266tlrl c1266tlrr
noncomputable def c1266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200497) c1266tll c1266tlr
noncomputable def c1266trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c830323c0c80cf2cfff4fffd33ff7cffd0fff7fffd
noncomputable def c1266trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f20cfcb33f23cfc8fcf2f33c83cf2cf3cbfcf2
noncomputable def c1266trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1266trlll c1266trllr
noncomputable def c1266trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033bfff20033b00ce0ffcb3ff2c3fc8cff2f3fc8fff2
noncomputable def c1266trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cce3333bccce0f3380cce0c33b30ce3c33b0cce
noncomputable def c1266trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c1266trlrl c1266trlrr
noncomputable def c1266trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1266trll c1266trlr
noncomputable def c1266trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3b33ce3cf3bf3ce30f3bc3ceff33803cec0f3833ce
noncomputable def c1266trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03ffff38003fc00ff3fce33f3bcfce0ff38ffce
noncomputable def c1266trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200654) c1266trrll c1266trrlr
noncomputable def c1266trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33fcc0fff03fc0cfff3cfc00ff03cff0f3f33cff00ff
noncomputable def c1266trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff03fff0fff33ffcc3fff33fc03ffc0fffc3ff
noncomputable def c1266trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52479) c1266trrrl c1266trrrr
noncomputable def c1266trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c1266trrl c1266trrr
noncomputable def c1266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c1266trl c1266trr
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1266t⟩
theorem c1266tllll_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tllll.values = true := by
  decide +kernel
theorem c1266tlllr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tlllr.values = true := by
  decide +kernel
theorem c1266tlll_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200640) c1266tllll c1266tlllr (by decide +kernel) c1266tllll_closed c1266tlllr_closed
theorem c1266tllrl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tllrl.values = true := by
  decide +kernel
theorem c1266tllrr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tllrr.values = true := by
  decide +kernel
theorem c1266tllr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c1266tllrl c1266tllrr (by decide +kernel) c1266tllrl_closed c1266tllrr_closed
theorem c1266tll_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1266tlll c1266tllr (by decide +kernel) c1266tlll_closed c1266tllr_closed
theorem c1266tlrll_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tlrll.values = true := by
  decide +kernel
theorem c1266tlrlr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tlrlr.values = true := by
  decide +kernel
theorem c1266tlrl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1266tlrll c1266tlrlr (by decide +kernel) c1266tlrll_closed c1266tlrlr_closed
theorem c1266tlrrl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tlrrl.values = true := by
  decide +kernel
theorem c1266tlrrr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tlrrr.values = true := by
  decide +kernel
theorem c1266tlrr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c1266tlrrl c1266tlrrr (by decide +kernel) c1266tlrrl_closed c1266tlrrr_closed
theorem c1266tlr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1266tlrl c1266tlrr (by decide +kernel) c1266tlrl_closed c1266tlrr_closed
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200497) c1266tll c1266tlr (by decide +kernel) c1266tll_closed c1266tlr_closed
theorem c1266trlll_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trlll.values = true := by
  decide +kernel
theorem c1266trllr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trllr.values = true := by
  decide +kernel
theorem c1266trll_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1266trlll c1266trllr (by decide +kernel) c1266trlll_closed c1266trllr_closed
theorem c1266trlrl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trlrl.values = true := by
  decide +kernel
theorem c1266trlrr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trlrr.values = true := by
  decide +kernel
theorem c1266trlr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c1266trlrl c1266trlrr (by decide +kernel) c1266trlrl_closed c1266trlrr_closed
theorem c1266trl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1266trll c1266trlr (by decide +kernel) c1266trll_closed c1266trlr_closed
theorem c1266trrll_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trrll.values = true := by
  decide +kernel
theorem c1266trrlr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trrlr.values = true := by
  decide +kernel
theorem c1266trrl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200654) c1266trrll c1266trrlr (by decide +kernel) c1266trrll_closed c1266trrlr_closed
theorem c1266trrrl_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trrrl.values = true := by
  decide +kernel
theorem c1266trrrr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trrrr.values = true := by
  decide +kernel
theorem c1266trrr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52479) c1266trrrl c1266trrrr (by decide +kernel) c1266trrrl_closed c1266trrrr_closed
theorem c1266trr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c1266trrl c1266trrr (by decide +kernel) c1266trrl_closed c1266trrr_closed
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c1266trl c1266trr (by decide +kernel) c1266trl_closed c1266trr_closed
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 2) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 16655365547
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccec0fcc323fc7ff1333b0310fc70fc00000fc00c73f1
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 18063365547
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300f03f333bff130cbccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 18959365547
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cf03f333bff130cbccecfc70310fc70fc00000fc00c4ff1
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 19087365547
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc403100000fcc3f3031
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300fccce30c80cec33bcce
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 20495373547
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33103f03fc00c43c000000c03300fc0
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3f3b03fc3fcff20c34c3233c8cce
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 20495389547
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc340310cc43f13f000fc0000cc00f003fc
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3f3b03fc3fcff203c8cf20fc8cce
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 20495413547
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fccfcc323cc8cce00c43f10000cc003f030d
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 20495421547
noncomputable def c1274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303fccfcc323cc8cce00c43f10000cc003f030d
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  decide +kernel
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 20495429547
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc340310cc43f13f000fc00000c033003fc
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ff3fc8cce30c8f3233c8fce
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 20495453547
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0cf4c3233380310000cc003f03f1
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 20495469547
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fccce33c8ff23f3833d00c43f103f00003300fc00ff0c32
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 20495493547
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc43f13f000fc00000c033003fc
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fccce3cc8cf23fc8fce
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 20495509547
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc43f13f000fc0000cc00f003fc
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ff3fc8cce3cc80f233c8fce
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 21839365547
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c403100000fcc3f3031
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00fc0e3fc7ff130c8cce
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 21903365547
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c403100000fcc3f3031
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00fc0e3fc7ff130c8cce
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 22607365547
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c403100000fcc3f3031
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec0cfc0e3fc7ff130c8cce
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 22671365547
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc403100000fcc3f3031
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc0ccc33f0cccceffc4c32f03bcce
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 23055365547
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcfce3fc8ccec0fc3f130c83fc00000fc00c4cf2
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 24399365547
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc4cf1f3c43f1c3f0031000303c03f3031
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc00ccc3f30ccceffc4c32f03bcce
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 24527365547
noncomputable def c1286tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x331c0cc4003130ff3c3fcc00c700fc00ff300c00000000c0003f303fc
noncomputable def c1286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff1fffc43ff133fc7cff1cffc7c3f103fc703f1f0cc403f130fc70ff1
noncomputable def c1286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1286tll c1286tlr
noncomputable def c1286trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cefcf3833ce0c33b30ceccf38c00e3033b30f20c0c830f2c003bc0ce
noncomputable def c1286trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03ff003f3cf0ff3c3300ff30c30cf0fc0c3c000cc0c30c30f33c3
noncomputable def c1286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1286trl c1286trr
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1286t⟩
theorem c1286tll_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tll.values = true := by
  decide +kernel
theorem c1286tlr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tlr.values = true := by
  decide +kernel
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1286tll c1286tlr (by decide +kernel) c1286tll_closed c1286tlr_closed
theorem c1286trl_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286trl.values = true := by
  decide +kernel
theorem c1286trr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286trr.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1286trl c1286trr (by decide +kernel) c1286trl_closed c1286trr_closed
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 24847365547
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3233c83f130c83320ff003100000c003f0331
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffcfc3c0ff33f030ccc30c38cce3f383c3
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 25167365547
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc403100000fcc3f3031
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3cfcce30cbc0e333b033
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 25359365547
noncomputable def c1289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcff33f38cf3c0fc3f130c83fc00000fc00c4cce
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  decide +kernel
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 25487365547
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc83f130c8cf20ff003100003c003f0331
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fccff30f38fce33cf03f
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 152997547
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3233380030fc400d00000fc00c430d
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 153077547
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f73f13fc7ff100c703100000fcc3f03f1
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f338c03330cc32ccf4f3dfcf4cce
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 15391437547
noncomputable def c1293tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c4f031fc0c7f0fc0000000fc3c3f00031
noncomputable def c1293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3433cd3cf34f3f1fc3c403f10cfc7f3f1
noncomputable def c1293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1293tll c1293tlr
noncomputable def c1293trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0fff0ce0c0fc30cefc0c8f00efc038f0ce
noncomputable def c1293trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff33f00cfc333f3ccfc0f3f
noncomputable def c1293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c1293trl c1293trr
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1293t⟩
theorem c1293tll_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tll.values = true := by
  decide +kernel
theorem c1293tlr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tlr.values = true := by
  decide +kernel
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1293tll c1293tlr (by decide +kernel) c1293tll_closed c1293tlr_closed
theorem c1293trl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trl.values = true := by
  decide +kernel
theorem c1293trr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293trr.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c1293trl c1293trr (by decide +kernel) c1293trl_closed c1293trr_closed
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 15391517547
noncomputable def c1294t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff0c0fc033f3c0383032fc0c830ce00fc4f0310c3c4f0fc0000000fc000c433fd
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1294t⟩
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 2) c1294t.values = true := by
  decide +kernel
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 1317797547
noncomputable def c1295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccfef3fbccdffc4ccd30cb3f1c0c43f1c3f0000f0f00fc00c4ff1
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1295t⟩
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  decide +kernel
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 2597797547
noncomputable def c1296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03ccfef3fbccdffc4ccd30cb3f1c0c43f1c3f0000f0f00fc00c4ff1
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1296t⟩
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  decide +kernel
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 8997797547
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ccd0cc403130c4f313ff3cfc0ff00fc0003c3c33f3ffc
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033cffec03f0cfffcbcf23fcbc323f34c3233c8cfe
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 10277797547
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3334c3233f80310003c3c03f03f1
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 16677797547
noncomputable def c1299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccfef3fbccdffc4ccd30cb3f1c0c43f1c3f0000f0f00fc00c4ff1
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1299t⟩
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  decide +kernel
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 23077797547
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdfff00310fc7cfc0003c3c03f03fc
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccfe30c8cf23fc8ffe
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 1317837547
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f3f03fcfff3c3c00000c00f000fc
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc8cfe3ff8c320fc4ccd3f34cf2
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 2597837547
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f30f8ccd30c8cfe0fc403103c7c3c0003c0003f0c0d
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 3877837547
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffc00c433103f3cfc00003c0f0f03fc
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc8cfe3ff8cf23f34c3203c83f2
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 7717837547
noncomputable def c1304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0c3cccd30c8f3203f00310003c3cfcf03f1
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1304t⟩
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  decide +kernel
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 8997837547
noncomputable def c1305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0c3cccd30c8f3203f00310003c3cfcf03f1
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1305t⟩
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  decide +kernel
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 10277837547
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc43fcfff0031fcf00fc00000c0f0f3cfc
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff233f8ffe30c8f323334fcd00c8cf2
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 15397837547
noncomputable def c1307tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c7f0fc000c4f031fc0f000fc00003f0003c0f0f0fc
noncomputable def c1307tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c334f00dfc03430cd0cfc4f3f13c3c7f0f100fc7f3f1
noncomputable def c1307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1307tll c1307tlr
noncomputable def c1307trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fbf03e0c3f8f0fe0c0cbf0320cf34f3cdfcf34f03e
noncomputable def c1307trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc0f3f0fcfcff3f0ccfcf33f3c0fff03f00cfff33f
noncomputable def c1307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c1307trl c1307trr
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1307t⟩
theorem c1307tll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tll.values = true := by
  decide +kernel
theorem c1307tlr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlr.values = true := by
  decide +kernel
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1307tll c1307tlr (by decide +kernel) c1307tll_closed c1307tlr_closed
theorem c1307trl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trl.values = true := by
  decide +kernel
theorem c1307trr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trr.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c1307trl c1307trr (by decide +kernel) c1307trl_closed c1307trr_closed
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 16677837547
noncomputable def c1308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccfe3ff8cf23f34c323fc83f1fff0031f3f0000f0f00fc0ff0ccd
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  decide +kernel
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
