import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c1182M : Machine 4 := unpackMachine4 1164237547
noncomputable def c1182tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa51803adf90b9600eb7e4cb28001ed4000280eb7e4015803adf900560007b502b28001ed40000000b794000000004000004127100000093ade528ca0007b50
noncomputable def c1182tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x75be0540029d6fcb100009388a04000016f281000075bca072ca3e6b7e46528b7ceda0aca3e6b7e4a65803adf9339600eb7e4a328f9adf900000002281
noncomputable def c1182tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1758253201380) c1182tlll c1182tllr
noncomputable def c1182tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15935bf3469464d6fcd1a67275bf2c739c9d6fcb1000a03db2c694c9d6fcb12e7275bf2c68cc9d6fcb1017275bf2c4acc9d6fcb1cb3275bf2c599c9d6fcb1
noncomputable def c1182tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa328f9db3472ca3e76cd1a65803db34739600f6cd12b28f9db34694600f6cd12e5803db3473964d6fcd1665935bf3469964d6fcd1015803db34599600f6cd1
noncomputable def c1182tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796260760785) c1182tlrl c1182tlrr
noncomputable def c1182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737882008753) c1182tll c1182tlr
noncomputable def c1182trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6528b7c34980560000a2e2b28f82687a8ca3e09a1ecb28f826878aca0000a1ea3280002878002800058a65280000e080003e09382000b049d62b2ca0000a1e
noncomputable def c1182trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa002d8f800280eb63ea659049e8bb3964127a2e6658b7ce8b80564127a2ea519049e8ba9960007a2ea518001e8b8b960007a2ece58001e8b8b964127a2e
noncomputable def c1182trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085480494) c1182trll c1182trlr
noncomputable def c1182trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e7293ad8f999ca4eb63e652893ad8f805ca4eb63ea53293ad8fa99c80eb63ece7203ad8f8b9c80eb63e017203ad8fa94c80eb63e667203ad8f8002a4eb63e
noncomputable def c1182trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6532b7cd7680002df04832b32001d76a8cc80075dacb32001d76a94d1d6f9c2cb2875be93a8ccbe6b63ece7293ad8f8accbe6b63ecb32f9ad8f805c80075da
noncomputable def c1182trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2859547407934) c1182trrl c1182trrr
noncomputable def c1182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737852106302) c1182trl c1182trr
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741418730370) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb7cd6f81d6f7cd693ac075800b7c13049c0038000), (unpackWindows 21 3 5 0x6739a672cce4b9cd299cb334664acc80b9652996528ca1594ce594cb1996172ca51802b00028000), c1182t⟩
theorem c1182tlll_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tlll.values = true := by
  decide +kernel
theorem c1182tllr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tllr.values = true := by
  decide +kernel
theorem c1182tll_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1758253201380) c1182tlll c1182tllr (by decide +kernel) c1182tlll_closed c1182tllr_closed
theorem c1182tlrl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tlrl.values = true := by
  decide +kernel
theorem c1182tlrr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tlrr.values = true := by
  decide +kernel
theorem c1182tlr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796260760785) c1182tlrl c1182tlrr (by decide +kernel) c1182tlrl_closed c1182tlrr_closed
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737882008753) c1182tll c1182tlr (by decide +kernel) c1182tll_closed c1182tlr_closed
theorem c1182trll_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trll.values = true := by
  decide +kernel
theorem c1182trlr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trlr.values = true := by
  decide +kernel
theorem c1182trl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085480494) c1182trll c1182trlr (by decide +kernel) c1182trll_closed c1182trlr_closed
theorem c1182trrl_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trrl.values = true := by
  decide +kernel
theorem c1182trrr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trrr.values = true := by
  decide +kernel
theorem c1182trr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2859547407934) c1182trrl c1182trrr (by decide +kernel) c1182trrl_closed c1182trrr_closed
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737852106302) c1182trl c1182trr (by decide +kernel) c1182trl_closed c1182trr_closed
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 2) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741418730370) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 1228237547
noncomputable def c1183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300320c0c803f10ccc43f3103f3433fc0fff0cfc000000c0c0003f00031
noncomputable def c1183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0f330c3383cce033ccfff230038f3f23f3cb03f2c3fc8cf0e
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1183t⟩
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tl.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183tr.values = true := by
  decide +kernel
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 2) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 1292277547
noncomputable def c1184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc403f10cfc4f331000c43331fccc4f3fcf03f033fc003f0000030303c0c0303f3f3fc
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3c33cf3cf3cf0cef003830cefc33bf0f20c0c8f0f2ffff40ffd0fff4fffdc00c8c00e
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1184t⟩
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tl.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 2572277547
noncomputable def c1185tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fc000c433fcccff0f3fc003f0c0fc00000c0c0f0303c0fc
noncomputable def c1185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f733f13cfc7f3f1fccc403f10ccc733313ccc433f1
noncomputable def c1185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1185tll c1185tlr
noncomputable def c1185trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330323c3cbfffdc00c830320fff73ffd03ff4cffdf3ff4fffd
noncomputable def c1185trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cf3c33bf0ce3003bc00e0c33b300f
noncomputable def c1185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c1185trl c1185trr
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1185t⟩
theorem c1185tll_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tll.values = true := by
  decide +kernel
theorem c1185tlr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tlr.values = true := by
  decide +kernel
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1185tll c1185tlr (by decide +kernel) c1185tll_closed c1185tlr_closed
theorem c1185trl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185trl.values = true := by
  decide +kernel
theorem c1185trr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185trr.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c1185trl c1185trr (by decide +kernel) c1185trl_closed c1185trr_closed
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 3852277547
noncomputable def c1186tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73fc3ff3ffc03f30fc00000c0c3003fc
noncomputable def c1186tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4ff1ffc43fdfcc43f10cc73313cc73f1
noncomputable def c1186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1186tll c1186tlr
noncomputable def c1186trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33bff2003b00e33cbcf2fff403230c8ff2
noncomputable def c1186trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcf38fce333bcce0f3bfce
noncomputable def c1186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1186trl c1186trr
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1186t⟩
theorem c1186tll_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tll.values = true := by
  decide +kernel
theorem c1186tlr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tlr.values = true := by
  decide +kernel
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1186tll c1186tlr (by decide +kernel) c1186tll_closed c1186tlr_closed
theorem c1186trl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186trl.values = true := by
  decide +kernel
theorem c1186trr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186trr.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1186trl c1186trr (by decide +kernel) c1186trl_closed c1186trr_closed
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 10252277547
noncomputable def c1187tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa03a5f932aa0007b505528001ed4294a0007b50000074eed200550007b5000000000400000000979400009da5e50aaa0007b50
noncomputable def c1187tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4bca0554a00e97e4a52803a5f900000002281ce5403a5f90aaa00e97e42e5403a5f9159500e97e4a65403a5f932aa00e97e4
noncomputable def c1187tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817970148) c1187tlll c1187tllr
noncomputable def c1187tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x567274bf2a554c9d2fca9a53274bf2a4b9c9d2fca9017274bf2a4aac9d2fca900009dd8a040001d2f895000a74bf2a72ac9d2fca9
noncomputable def c1187tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x552874bf3473951d2fcd12aa874bf3472aa1d2fcd12e5474bf3455951d2fcd1ce7274bf2a400280f6ca9015474bf3469951d2fcd1
noncomputable def c1187tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2859539299497) c1187tlrl c1187tlrr
noncomputable def c1187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 114487937) c1187tll c1187tlr
noncomputable def c1187trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aa80000e0b2aa00f6cd1552803db34694a00f6cd1a65403db34739500f6cd1015403db344b9500f6cd1565403db344aaa00f6cd1
noncomputable def c1187trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5528001e8995950007a26a654001e89b3950007a26a52800028780550000a26a5280000e08002800048acaa80002878b950007a26
noncomputable def c1187trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462973236098) c1187trll c1187trlr
noncomputable def c1187trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa67203a54fa94c80e953e2e7203a54f959c80e953e2ab203a54fb2ac80e953e002403a76c8002800953e017203a54f954c80e953e
noncomputable def c1187trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2203a58fe94c80074da000a74ed368aaa00e9a6e2ab2001d36b2ac80074da000a9da54f80001d2c9460172001d36954c80074da
noncomputable def c1187trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546704418110) c1187trrl c1187trrr
noncomputable def c1187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22847666726) c1187trl c1187trr
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837393374417) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xe9da76901d200240038000), (unpackWindows 20 3 5 0xce734ce559c9739a532aa672ac955901734a5154a65542aa99caa9952b2a2e5402a80028000), c1187t⟩
theorem c1187tlll_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tlll.values = true := by
  decide +kernel
theorem c1187tllr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tllr.values = true := by
  decide +kernel
theorem c1187tll_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817970148) c1187tlll c1187tllr (by decide +kernel) c1187tlll_closed c1187tllr_closed
theorem c1187tlrl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tlrl.values = true := by
  decide +kernel
theorem c1187tlrr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tlrr.values = true := by
  decide +kernel
theorem c1187tlr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2859539299497) c1187tlrl c1187tlrr (by decide +kernel) c1187tlrl_closed c1187tlrr_closed
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 114487937) c1187tll c1187tlr (by decide +kernel) c1187tll_closed c1187tlr_closed
theorem c1187trll_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trll.values = true := by
  decide +kernel
theorem c1187trlr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trlr.values = true := by
  decide +kernel
theorem c1187trl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462973236098) c1187trll c1187trlr (by decide +kernel) c1187trll_closed c1187trlr_closed
theorem c1187trrl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trrl.values = true := by
  decide +kernel
theorem c1187trrr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trrr.values = true := by
  decide +kernel
theorem c1187trr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546704418110) c1187trrl c1187trrr (by decide +kernel) c1187trrl_closed c1187trrr_closed
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22847666726) c1187trl c1187trr (by decide +kernel) c1187trl_closed c1187trr_closed
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837393374417) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 16652277547
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff43ffdfccc433313ccc403f1fcff033fc3cff3c0c000000c0c0003f00031
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffff0ce0c338f0ce0cffff0f2300383032ffff700323c3cbc00e
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 20492277547
noncomputable def c1189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73fc3ff3ffc03f30fc00000c0c3003fc
noncomputable def c1189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4ff1ffc43fdfcc43f10cc73313cc73f1
noncomputable def c1189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1189tll c1189tlr
noncomputable def c1189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33bff2003b00e33cbcf2fff403230c8ff2
noncomputable def c1189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffcf38fce333bcce0f3bfce
noncomputable def c1189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1189trl c1189trr
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1189t⟩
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
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1189trl c1189trr (by decide +kernel) c1189trl_closed c1189trr_closed
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 21772277547
noncomputable def c1190tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73fc3ff3ffc03f30fc00000c0c3003fc
noncomputable def c1190tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4ff1ffc43fdfcc43f10cc73313cc73f1
noncomputable def c1190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1190tll c1190tlr
noncomputable def c1190trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33bff2003b00e33cbcf2fff403230c8ff2
noncomputable def c1190trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffcf38fce333bcce0f3bfce
noncomputable def c1190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1190trl c1190trr
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1190t⟩
theorem c1190tll_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tll.values = true := by
  decide +kernel
theorem c1190tlr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tlr.values = true := by
  decide +kernel
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1190tll c1190tlr (by decide +kernel) c1190tll_closed c1190tlr_closed
theorem c1190trl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190trl.values = true := by
  decide +kernel
theorem c1190trr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190trr.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1190trl c1190trr (by decide +kernel) c1190trl_closed c1190trr_closed
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 23052277547
noncomputable def c1191tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73fc3ff3ffc03f30fc00000c0c3003fc
noncomputable def c1191tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4ff1ffc43fdfcc43f10cc73313cc73f1
noncomputable def c1191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1191tll c1191tlr
noncomputable def c1191trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33bff2003b00e33cbcf2fff403230c8ff2
noncomputable def c1191trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffcf38fce333bcce0f3bfce
noncomputable def c1191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1191trl c1191trr
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1191t⟩
theorem c1191tll_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tll.values = true := by
  decide +kernel
theorem c1191tlr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tlr.values = true := by
  decide +kernel
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1191tll c1191tlr (by decide +kernel) c1191tll_closed c1191tlr_closed
theorem c1191trl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191trl.values = true := by
  decide +kernel
theorem c1191trr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191trr.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1191trl c1191trr (by decide +kernel) c1191trl_closed c1191trr_closed
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 76317547
noncomputable def c1192tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce5803adf9000280eb7e4db1803adf9199600eb7e40158001ed418ca0007b5000000000400000000b794001075be7132ca0007b50
noncomputable def c1192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36c600f6cd1667275bf2c739c9d6fcb1000a03db2c41b61d6fcb1000005bca040001d6f8950000b7cf6876cc9d6fcb1
noncomputable def c1192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1192tll c1192tlr
noncomputable def c1192trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce58001e8b80560000a2edb18001e8b99960007a2e000a00016298ca0000a1ece5803db344aca000038265280000e0b2ca0000a1e
noncomputable def c1192trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2df14030172001d7698cc80075dacb32001d76b39c80eb63e06d803ad8fb6cc80eb63e667203ad8f800d9d6f64e
noncomputable def c1192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671135294) c1192trl c1192trr
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1758253247697) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d6f01d6002c0038000), (unpackWindows 13 3 5 0x1bce72cce76cce59463280db3396332cdb1802b00028000), c1192t⟩
theorem c1192tll_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tll.values = true := by
  decide +kernel
theorem c1192tlr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tlr.values = true := by
  decide +kernel
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1192tll c1192tlr (by decide +kernel) c1192tll_closed c1192tlr_closed
theorem c1192trl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trl.values = true := by
  decide +kernel
theorem c1192trr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trr.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671135294) c1192trl c1192trr (by decide +kernel) c1192trl_closed c1192trr_closed
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1758253247697) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 140317547
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc33003830ce0c0c80ffdc00c8f0f200fc400310ccc400fc00000c0c00cff003fd
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 204317547
noncomputable def c1194tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339600eb7e4000a03adf9112600eb7e4965803adf924ca0007b5000000000400000000b7940158001ed432ca0007b50
noncomputable def c1194tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x259600f6cd1ce7275bf2c400280f6cb1449803db34512c9d6fcb1000005bca040001d6f895022475bf2c659c9d6fcb1
noncomputable def c1194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1194tll c1194tlr
noncomputable def c1194trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x33960007a2e015800028b91260007a2e9658001e8ba4ca0000a1e2b280000e0994a0000382000a000162b2ca0000a1e
noncomputable def c1194trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2df14030172001d76a4cc80075dacb32001d76b39c80eb63e022403ad8f912c80eb63e967203ad8f80041d6f946
noncomputable def c1194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671135294) c1194trl c1194trr
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3544959642833) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d6f01d6002c0038000), (unpackWindows 13 3 5 0x6739967289672ca499402259cb2596224c015800200028000), c1194t⟩
theorem c1194tll_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tll.values = true := by
  decide +kernel
theorem c1194tlr_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tlr.values = true := by
  decide +kernel
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1194tll c1194tlr (by decide +kernel) c1194tll_closed c1194tlr_closed
theorem c1194trl_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194trl.values = true := by
  decide +kernel
theorem c1194trr_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194trr.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671135294) c1194trl c1194trr (by decide +kernel) c1194trl_closed c1194trr_closed
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3544959642833) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 396317547
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc40ffd0ccc40031030c43f310cff000fc033f0c0c0000000f0033f003ffc
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cce03f0ccf0e3ffc8c00e0c33b03f23cfc8f0f20c0c83f323f3cb0ff2
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 460317547
noncomputable def c1196tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce5803adf9000000022812e5803adf9005600eb7e4a49803adf9259600eb7e4cb28001ed40aca0007b509328001ed400003e3b79400000000400000000b7940158001ed4000280eb7e4
noncomputable def c1196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5600f6cd1a49803db34739c9d6fcb12e7275bf2c659c9d6fcb1000a03db2c59491d6fcb1017275bf2c40001d6f895000005bca04000476f281000a75bf2c692c9d6fcb1
noncomputable def c1196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65176193) c1196tll c1196tlr
noncomputable def c1196trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce58001e8b8002800b63e2e58001e8b80560000a2ea498001e8ba5960007a2ecb280002878002800058a93280002878aca0000382965803db34739600f6cd165280000e08002adf1da2
noncomputable def c1196trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x562df1a6e0000b7c500e4cc80075da0172001d768acc80075dacb32001d76b39c80eb63e000af8ed8f8b9c80eb63e017203ad8fa92c80eb63e967203ad8f8aca1d6f946
noncomputable def c1196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737583670846) c1196trl c1196trr
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796180573393) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf8ed6f89d6f01d6002c0038000), (unpackWindows 16 3 5 0xce732ce4b9cd259017396524ca159465259cb2596172ca49802b00028000), c1196t⟩
theorem c1196tll_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tll.values = true := by
  decide +kernel
theorem c1196tlr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tlr.values = true := by
  decide +kernel
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65176193) c1196tll c1196tlr (by decide +kernel) c1196tll_closed c1196tlr_closed
theorem c1196trl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196trl.values = true := by
  decide +kernel
theorem c1196trr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196trr.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737583670846) c1196trl c1196trr (by decide +kernel) c1196trl_closed c1196trr_closed
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796180573393) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 524317547
noncomputable def c1197tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x280eb7e4015803adf924ca3e3bb50cb28001ed40aca3e3bb50cb28f8eed400560007b502b28001ed40000000b794000000004000004507100000083ade524ca0007b50
noncomputable def c1197tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d6f281000075be25400020e2281ce591dadf900000002281000005bca06926476b7e42e591dadf9339600eb7e42e5803adf9259600eb7e401591dadf92596476b7e4
noncomputable def c1197tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2827700058084) c1197tlll c1197tllr
noncomputable def c1197tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x259ced6fcb1ce73b5bf2c692ced6fcb1a525b5bf2c405ced6fcb12e73b5bf2c659c9d6fcb1ce7275bf2c692c9d6fcb1a52475bf2c405c9d6fcb12e7275bf2c4002ed6fcb1
noncomputable def c1197tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b280000e0994a00003822e591ddb3465964776cd1ce591ddb34739600f6cd101591ddb344b9600f6cd1015803db34692600f6cd1965803db3469264776cd1
noncomputable def c1197tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672099505) c1197tlrl c1197tlrr
noncomputable def c1197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 701955249) c1197tll c1197tlr
noncomputable def c1197trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29260007a2e2e58001e8b80560000a2ecb28f8a287994a2df1da20158001e8bb2ca0000a1e2b28f8a2878aca0000a1e000a0001628002c50758a9328000287a4ca3e28a1e
noncomputable def c1197trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa03ad8fa94900eb63e9658f8ee8bb3963e3ba2e000a002d8fa5964507a2ece59141e8ba9264507a2ece58001e8b80564507a2e2e59141e8b8b963e3ba2e
noncomputable def c1197trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2582885988910) c1197trll c1197trlr
noncomputable def c1197trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5cc76b63ea4b31dad8fa59ca0eb63ea4b283ad8f8b9ca0eb63ece7283ad8f8002a0eb63ea52483ad8fa59c80eb63ea4b203ad8f8b9c80eb63ece7203ad8f805ca0eb63e
noncomputable def c1197trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb28b7c69b80002df14032b32f8ed76a4ccbe3b5dacb32f8ed768acc80075da9332001d76994a1d6f94696731dad8fb39cc76b63e0172001d76b2cc80075da
noncomputable def c1197trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797999281726) c1197trrl c1197trrr
noncomputable def c1197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24831243838) c1197trl c1197trr
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65176450) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf8ed6f89d6f8ed683ac075800b7c51141c0038000), (unpackWindows 17 3 5 0x673996725ce692c80b9652996524ca1594a5259cb2596172ca49802b00028000), c1197t⟩
theorem c1197tlll_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tlll.values = true := by
  decide +kernel
theorem c1197tllr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tllr.values = true := by
  decide +kernel
theorem c1197tll_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2827700058084) c1197tlll c1197tllr (by decide +kernel) c1197tlll_closed c1197tllr_closed
theorem c1197tlrl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tlrl.values = true := by
  decide +kernel
theorem c1197tlrr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tlrr.values = true := by
  decide +kernel
theorem c1197tlr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672099505) c1197tlrl c1197tlrr (by decide +kernel) c1197tlrl_closed c1197tlrr_closed
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 701955249) c1197tll c1197tlr (by decide +kernel) c1197tll_closed c1197tlr_closed
theorem c1197trll_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trll.values = true := by
  decide +kernel
theorem c1197trlr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trlr.values = true := by
  decide +kernel
theorem c1197trl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2582885988910) c1197trll c1197trlr (by decide +kernel) c1197trll_closed c1197trlr_closed
theorem c1197trrl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trrl.values = true := by
  decide +kernel
theorem c1197trrr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trrr.values = true := by
  decide +kernel
theorem c1197trr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797999281726) c1197trrl c1197trrr (by decide +kernel) c1197trrl_closed c1197trrr_closed
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24831243838) c1197trl c1197trr (by decide +kernel) c1197trl_closed c1197trr_closed
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65176450) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 588317547
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c83032c30c80ffd0fcc403f1c00c800310cff03ffc33f00000030300ccc0003f03331
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc30300c0f030f338cf0e0c33800033003b0ff23ffcb03f23c3c8fcf23cfc8cc0e
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200498) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200498) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 716317547
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff33003830ce0c0c80ffdc00c8f0f20ccc43ffc000c400fc00000c0c00cff003f1
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 844317547
noncomputable def c1200tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339600eb7e4000a03adf9132600eb7e4965803adf924ca0007b5000000000400000000b7940158001ed432ca0007b50
noncomputable def c1200tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x259600f6cd1ce7275bf2c400280f6cb14c9803db34532c9d6fcb1000005bca040001d6f895026475bf2c659c9d6fcb1
noncomputable def c1200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1200tll c1200tlr
noncomputable def c1200trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x33960007a2e015800028b93260007a2e9658001e8ba4ca0000a1e2b280000e0994a0000382000a000162b2ca0000a1e
noncomputable def c1200trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2df14830172001d76a4cc80075dacb32001d76b39c80eb63e026403ad8f932c80eb63e967203ad8f80049d6f946
noncomputable def c1200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671135294) c1200trl c1200trr
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3544959642833) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d6f01d6002c0038000), (unpackWindows 13 3 5 0x6739967299672ca499402659cb2596264c015800240028000), c1200t⟩
theorem c1200tll_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tll.values = true := by
  decide +kernel
theorem c1200tlr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tlr.values = true := by
  decide +kernel
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1200tll c1200tlr (by decide +kernel) c1200tll_closed c1200tlr_closed
theorem c1200trl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200trl.values = true := by
  decide +kernel
theorem c1200trr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200trr.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671135294) c1200trl c1200trr (by decide +kernel) c1200trl_closed c1200trr_closed
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3544959642833) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 1036317547
noncomputable def c1201tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x965803adf9339600eb7e4d49803adf9000280eb7e4015803adf90b9600eb7e49328001ed400560007b502b28001ed40000000b794000000004000003e29100000114ade532ca0007b50
noncomputable def c1201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15803db34752600f6cd1ce7275bf2c4b9c9d6fcb1967275bf2c400280f6cb1017275bf2c40029d6fcb1a6a475bf2c4000256f28100011488a04000016f281000075be25752c9d6fcb1
noncomputable def c1201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c1201tll c1201tlr
noncomputable def c1201trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9658001e8bb3960007a2ed498001e8b8aca2df1d26015800028b8b960007a2e93280002878002800058a000af8a5628aca0000382965803db34739600f6cd165280000e0b2ca0000a1e
noncomputable def c1201trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xcb32001d7680002df14832b32001d76994d1d6f9460172001d76a4cc80075dace7203ad8f8b9c80eb63e967203ad8f805c80eb63e000a002d8fa9a900eb63ed4b203ad8f8002c52b63e
noncomputable def c1201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23150631470) c1201trl c1201trr
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796180573393) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5be275be29580eb0016f8a40038000), (unpackWindows 17 3 5 0x329ace732ce4b9cea59017396524ca1594a6a59cb2596172cd49802b00028000), c1201t⟩
theorem c1201tll_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tll.values = true := by
  decide +kernel
theorem c1201tlr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tlr.values = true := by
  decide +kernel
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c1201tll c1201tlr (by decide +kernel) c1201tll_closed c1201tlr_closed
theorem c1201trl_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201trl.values = true := by
  decide +kernel
theorem c1201trr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201trr.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23150631470) c1201trl c1201trr (by decide +kernel) c1201trl_closed c1201trr_closed
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796180573393) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 1100317547
noncomputable def c1202tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a0752600eb7e4965803adf9339600eb7e49328001ed432ca0007b5000000000400000000b7940158001ed4000280eb7e4
noncomputable def c1202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x259600f6cd1ce7275bf2c400280f6cb1d49803db34752c9d6fcb1000005bca040001d6f8952ea475bf2c659c9d6fcb1
noncomputable def c1202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65180289) c1202tll c1202tlr
noncomputable def c1202trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce58001e8b80560000a2ed498001e8ba5960007a2e9328000287b2ca0000a1e2b280000e0994a0000382000a0001628002adf1d26
noncomputable def c1202trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2df14830172001d76a4cc80075dacb32001d76b39c80eb63e2ea403ad8fb52c80eb63e967203ad8f805d1d6f946
noncomputable def c1202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671135294) c1202trl c1202trr
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3544959642833) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x16f89d6f01d6002c0038000), (unpackWindows 13 3 5 0xbace732ce752ce59493285d4b3964b2cd49802b00028000), c1202t⟩
theorem c1202tll_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tll.values = true := by
  decide +kernel
theorem c1202tlr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tlr.values = true := by
  decide +kernel
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65180289) c1202tll c1202tlr (by decide +kernel) c1202tll_closed c1202tlr_closed
theorem c1202trl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202trl.values = true := by
  decide +kernel
theorem c1202trr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202trr.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671135294) c1202trl c1202trr (by decide +kernel) c1202trl_closed c1202trr_closed
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3544959642833) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
