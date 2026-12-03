import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part014
noncomputable def c1183M : Machine 4 := unpackMachine4 6271169207
noncomputable def c1183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cc070010c04f013f003c0cf030c000000c03300001
noncomputable def c1183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e0fcb3f203c80320ccb0f20ff40fdc3f433dcf04fc1ccf73fd
noncomputable def c1183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1183tll c1183tlr
noncomputable def c1183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf303cf0f3ccccc330cccf3300cc3fecff80fe0cfb33ec3fb033
noncomputable def c1183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cfcc3cc0f0c3c00fcfccff3c03cf0f
noncomputable def c1183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1183trl c1183trr
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1183t⟩
theorem c1183tll_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tll.values = true := by
  decide +kernel
theorem c1183tlr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tlr.values = true := by
  decide +kernel
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1183tll c1183tlr (by decide +kernel) c1183tll_closed c1183tlr_closed
theorem c1183trl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183trl.values = true := by
  decide +kernel
theorem c1183trr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183trr.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1183trl c1183trr (by decide +kernel) c1183trl_closed c1183trr_closed
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 11368769207
noncomputable def c1184tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32ac201c5c8002627400000022019e27565598278b8000201000098b0804049c5956609e27165598278b813161000000000400000013161000015655840049d595660
noncomputable def c1184tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x317200003820008000162893c262cadd24f0cab2b3713c32acacdc4f098b2b74049b2acc399e26cab30e4049a62cc39012600270e67898009c399e2698b30e400232acacd
noncomputable def c1184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536909997) c1184tll c1184tlr
noncomputable def c1184trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x93c01315b2c4f004c56cb13c558e9ae0009563a6b893c558e9ae000804c56c8002458e9ae24f1163a6b893c012e9aec4f00002e98002012e9aec4f004ba6bb13c458e9ae
noncomputable def c1184trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x45b2ac7579e16cab1d5c045a62c75701160025d1e78580097479e1698b1d5f13c55955b2b90e000120c00255955b224f116556cb13c45955b224f156556c80458000483
noncomputable def c1184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 609834418) c1184trl c1184trr
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 634581420966) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x156562ca8131655898b00048000), (unpackWindows 8 3 5 0xc4f049e278bcf1301278b900020000), c1184t⟩
theorem c1184tll_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tll.values = true := by
  decide +kernel
theorem c1184tlr_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tlr.values = true := by
  decide +kernel
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536909997) c1184tll c1184tlr (by decide +kernel) c1184tll_closed c1184tlr_closed
theorem c1184trl_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184trl.values = true := by
  decide +kernel
theorem c1184trr_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184trr.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 609834418) c1184trl c1184trr (by decide +kernel) c1184trl_closed c1184trr_closed
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 2) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 634581420966) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 12613569207
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc803203f43fd0cc80010c040c000003000f000c1
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf303c30f3c3ccf33fccc330c380333ccc00f
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 12645569207
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3203f43fd00f4301030433d3f00cc00f00f000000c000300001
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccf303cff3003c30f3ccc03330cc03e03c83f20cf8cf3
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 12648769207
noncomputable def c1187tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3010000430010f00433c0000000cc000f003fc0
noncomputable def c1187tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f4c0fd033f40f3d03c043f010030400fd
noncomputable def c1187tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c1187tlll c1187tllr
noncomputable def c1187tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f230cc8cf32003c80c3233ff40032300c8cc32
noncomputable def c1187tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc003e030f80ff2333c803f230fc8cff2
noncomputable def c1187tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1187tlrl c1187tlrr
noncomputable def c1187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1187tll c1187tlr
noncomputable def c1187trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3ccccc3f33cfccf3c33cc0cc0c330f0cc3333
noncomputable def c1187trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303f300f0303cc00fccfcf3ff30003c300f
noncomputable def c1187trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c1187trll c1187trlr
noncomputable def c1187trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c0f0f33c3c330fcf03c030f30c3f330f
noncomputable def c1187trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f33cf0ff3f3ccf0c33f30cf0f33c33cf
noncomputable def c1187trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212751) c1187trrl c1187trrr
noncomputable def c1187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15375) c1187trl c1187trr
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1187t⟩
theorem c1187tlll_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tlll.values = true := by
  decide +kernel
theorem c1187tllr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tllr.values = true := by
  decide +kernel
theorem c1187tll_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c1187tlll c1187tllr (by decide +kernel) c1187tlll_closed c1187tllr_closed
theorem c1187tlrl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tlrl.values = true := by
  decide +kernel
theorem c1187tlrr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tlrr.values = true := by
  decide +kernel
theorem c1187tlr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1187tlrl c1187tlrr (by decide +kernel) c1187tlrl_closed c1187tlrr_closed
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1187tll c1187tlr (by decide +kernel) c1187tll_closed c1187tlr_closed
theorem c1187trll_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trll.values = true := by
  decide +kernel
theorem c1187trlr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trlr.values = true := by
  decide +kernel
theorem c1187trl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c1187trll c1187trlr (by decide +kernel) c1187trll_closed c1187trlr_closed
theorem c1187trrl_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trrl.values = true := by
  decide +kernel
theorem c1187trrr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trrr.values = true := by
  decide +kernel
theorem c1187trr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212751) c1187trrl c1187trrr (by decide +kernel) c1187trrl_closed c1187trrr_closed
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15375) c1187trl c1187trr (by decide +kernel) c1187trl_closed c1187trr_closed
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 2) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 15170369247
noncomputable def c1188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f01f3c070001f00040f01f0f00f00c0000003c0c0f000001
noncomputable def c1188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3ffc3f20c0cc30ffc00c803f2003f700fd000cb03f2
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65281) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1188t⟩
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tl.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tr.values = true := by
  decide +kernel
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65281) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 15170369447
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x1fc0043cfc3f3f3fcfcfcf00f03c0000003c03cf000cfc
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330330c3ffc03200fc83033003f7c0fd0fcf4ff3dffcf40032
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 5 3 2 0x3f3c3f00), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 2) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 15170369587
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc003200fc83033000040f010000003c03c0f000fd
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 2) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 16450369227
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf01c3c070001cc330000130004c3c03003003c0000030000c0f0030cc
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fcc3f200fcb03f20c0cf00fd000c8f03d0fc073f01003f70032
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52993) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52993) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 16450369327
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0f4000103c04f03d00c3030cc000000c0000f003ccc
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc3c330cccc30ff030c803f2003f40cfd000c83033
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 16450369427
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c3fc00323c0f400fd00fc830fc0000403c000003f0003c0f00f01
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 16450369447
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fc00fd000c803f2000040f010000003c00c3f0f03d
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 16450369527
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf013c0f40ffc0fff000010c3f003fc0000003c003f0033fc
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff000c803f23c3f4f3fd3fff40ff2
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 16450369547
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd3c3f4000103c04f03d0c3f033fc0000003c003f003ffc
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff000c803f23cff40ffd3fff40ff2
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 17736769207
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf013fc07c00103c070f01f0f0000010000003c0c0f030001
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3fcf00e0c0cc30ff00fcb03f2c03f40032c00cbc3f2
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 17743169207
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfdf0304f0c100307cf013fc0700c103c040001c000703c00000003c0f0f030f01
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ff30fff00cc0033c00cc3033f0038000ec003b03f2000c803f2f0fc8f00e
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 17755969207
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc30ff00038300e3c03800fd000c800010000003c003c0403f2
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 17787969207
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f803f203fc8f03e03c0400fd0000003c0000040032
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff03ff83ffe00ff833fe3cff8fffe
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 17791169207
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc03f23c0f8303303c0400fd0000003c0000040032
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 19010369387
noncomputable def c1202tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f2c2010008001e29400000022014beb95e6cf2afae579b3c000078b08052fa80f9b3cabea03e6cf000065796100000000040000000f1610011203e6cf0044e579b3c
noncomputable def c1202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12fa8000383abea0000e0c00265794b20008000122800200f14b201120000e0df579f2bced225ebcaf3b5f578007cd50008bcaf3348978007cd5225e7caf3b5f57af2bced
noncomputable def c1202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 569556173) c1202tll c1202tlr
noncomputable def c1202trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f57af36dd7012603e576df579f36dd70112001df1c8979f36dd7225ebcdb75df5780f9aaf225f95e6abc0022f369a77d5e0002a7c0021f369a7225e03e6abdf57e579aaf
noncomputable def c1202trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4beabcadf9eafaaf2b7e74bea7cadf9eafa9f2b7e70112bcadf9d2fa80077e7abea001df9d2fde5795dbabf603e576c049e5795dbabf795e576c0449f2b7e7
noncomputable def c1202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304999990747) c1202trl c1202trr
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590423788191) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x195e407c80f15e567cac0038000), (unpackWindows 7 3 5 0x157d52fabeaf225e02240020000), c1202t⟩
theorem c1202tll_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tll.values = true := by
  decide +kernel
theorem c1202tlr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tlr.values = true := by
  decide +kernel
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 569556173) c1202tll c1202tlr (by decide +kernel) c1202tll_closed c1202tlr_closed
theorem c1202trl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202trl.values = true := by
  decide +kernel
theorem c1202trr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202trr.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304999990747) c1202trl c1202trr (by decide +kernel) c1202trl_closed c1202trr_closed
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590423788191) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 19010369547
noncomputable def c1203tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8804044deb7abc4bd77adeaf16f5deb7abc011203deaf12f580f7abc0000000040000000f161000017ac58416f580f7abc
noncomputable def c1203tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ade001ef34897d6f5bad7adf5bd6eb48978007bcd00095bd62948979ef5bad000158b080400200078a500087bd6295eb79ef5bad
noncomputable def c1203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31638017) c1203tll c1203tlr
noncomputable def c1203trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1135bd5f1deb7800099f0112001df1c0449ef57c74be60000e0d6f98000383000803c52c80025eb14b201120000e0c897800099f
noncomputable def c1203trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16f5d6f57df4bd67bd5f7d6f59ef57df4bd75bd5f7d2f580077df7ade03dd75c897deb75d77adf7add75d6f580077df
noncomputable def c1203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590424798679) c1203trl c1203trr
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872074) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbd6e03deb7a9ef5bd6203c40038000), (unpackWindows 7 3 5 0xf5bc897adeb4bd602240020000), c1203t⟩
theorem c1203tll_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tll.values = true := by
  decide +kernel
theorem c1203tlr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tlr.values = true := by
  decide +kernel
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31638017) c1203tll c1203tlr (by decide +kernel) c1203tll_closed c1203tlr_closed
theorem c1203trl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trl.values = true := by
  decide +kernel
theorem c1203trr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trr.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590424798679) c1203trl c1203trr (by decide +kernel) c1203trl_closed c1203trr_closed
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872074) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 19010369587
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f20c0cff0fd003f4f0fd000cbf3fc0000433fc0000003c03cff00f01
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffff0ff0cffc30ff3c0fff03f3c3fcf3ff
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 2) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 1093577227
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203383c1000000c00040fd
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 1093577247
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203383c1000000c00040fd
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 1093577267
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203383c1000000c00040fd
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 1093577287
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cc03200380ce03043c1000000c00040fd
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 1093577327
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203383c1000000c00040fd
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 1093577347
noncomputable def c1210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203383c1000000c00040fd
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1210t⟩
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  decide +kernel
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 1093577367
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203383c1000000c00040fd
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 1093577387
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cc03200380ce03043c1000000c00040fd
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 1093577427
noncomputable def c1213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c3303f403200380c10f0403c0000c00000403d
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1213t⟩
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  decide +kernel
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 1093577447
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33033b0ce00c80fdc3f7032cf04c010f04001000003cc004fc1
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 1093577467
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfdcf04fc13004001c0043c10ff00fcc3f003c0003000c0f33fc
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f38c330f3b0ce333b3ce303b03230cb3fd33f43fd00c80ce
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 1093577487
noncomputable def c1216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203383c1000003c00040fd
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1216t⟩
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  decide +kernel
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 1093577547
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce03043c1000003c00040fd
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 1093577587
noncomputable def c1218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c80ce30cc3c1000003c00040fd
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1218t⟩
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  decide +kernel
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 1096777207
noncomputable def c1219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce0f0403d000000103040fd
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1219t⟩
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  decide +kernel
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 1099977207
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc00e03380fd00000010f04032
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 2383177207
noncomputable def c1221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce30cc0fd00000010f04032
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1221t⟩
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  decide +kernel
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 8783177207
noncomputable def c1222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce30cc0fd00000010f04032
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1222t⟩
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  decide +kernel
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 15183177207
noncomputable def c1223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3300fc0ce00c800e00cc3c100f40010000c0003040fd
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1223t⟩
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  decide +kernel
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 1109577207
noncomputable def c1224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc0ce0f38f3300c80fd0ff400100003000f04332
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1224t⟩
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  decide +kernel
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 2392777207
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf073013c043c1c004c0100030000004301
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0cec338c33c0c80f203f70fd00cb0f2
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 15192777207
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00c80f203383c130f40010003c000c040fd
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 1125577227
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0fec3f803203f70fdc0cb3c130043c10004000c000c0cc004fc1
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 1125577247
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe30cc03203f70fd03f83c1cf040010000c0cc004fc1
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 1125577267
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c33c0cb0fd00c80fe3f043c1cf040010000c0cc0040fd
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 1125577287
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f070c133043c100070010000c0030300c1
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0fec3fb03300c803ec0f40fdc3f703e
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 1125577327
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303f403203f8001000000c30303c1
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 1125577447
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0fec3f803203f70fdc0c8fc10f073c1c00400030f0001f007fc1
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 1125577467
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d03f43c1fff000130f4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc3fe03fbcfefff8032f0c8ffdf3f43fdfff7c3e
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 1128777207
noncomputable def c1234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203f8c3d00000010f040fd
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1234t⟩
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  decide +kernel
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 1131977207
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc83fd3ff7ffd03f4cfd00000010f07cfd
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8c3333fbcfe30fbc3e03f83fe
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 2415177207
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cf032c3f403203f8fc10f073c1c004000c00000130040fd
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 15215177207
noncomputable def c1237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc03203f8c330f04c3d0003c0000040fd
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  decide +kernel
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 2370385227
noncomputable def c1238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c3300c80fdc3f4001000300cc0043f2
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1238t⟩
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  decide +kernel
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 2370385247
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c3300c80fdc3f4001000300cc0043f2
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 2370385267
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c3300c80fdc3f4001000300cc0043f2
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 2370385347
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f7c0103f7001000300c0004c01
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333cff2c0c83f2cfcbff2
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 2370385387
noncomputable def c1242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f230cc0fd000300c0004032
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1242t⟩
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  decide +kernel
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 2370385427
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd00cb03df00403d03f4001c004c000003000c0f0c01
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fffc8c33f03c3f2cfc8cf203cb0f2f3c8ff2
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 2370385447
noncomputable def c1244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333cff20fcb3f2ffc803203f70fdc004000c0f00013007032
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1244t⟩
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  decide +kernel
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 2370385487
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c3300c80fdc3f4001000303cc0043f2
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 2370385567
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc0103f70fd00070010003000c0f0c01
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f03cccfcfc8ff233cbcf20fcbff2
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 2370385587
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cc3f230ccff30ff400103f70fc000303ccff0032
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 3650385207
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cb0fd00cb03d0000001c0040fd
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fff20fcb3f23fc8c33
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 4933585207
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc038ff2ffc8c330fcb0fd00cb001000000103f73f2
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 4949585207
noncomputable def c1250tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfd030f43c3d000f4000103004303d0cc00fc0000c00f0000000030000f000f300
noncomputable def c1250tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc80ff2003c8033230cc803f2030c80032300c803fd033f4ccfd30ff4cc32
noncomputable def c1250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1250tll c1250tlr
noncomputable def c1250trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0cc3c33f333bc0ce33338303300338c30ef0c38cc0e3003bc00ef3038c0ce
noncomputable def c1250trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3cf3cf0f33c30cf3c33cfccf0c03c3cf3cf3cc30f30cccf3333cc3cc3c0f
noncomputable def c1250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212019) c1250trl c1250trr
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c1250t⟩
theorem c1250tll_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tll.values = true := by
  decide +kernel
theorem c1250tlr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tlr.values = true := by
  decide +kernel
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1250tll c1250tlr (by decide +kernel) c1250tll_closed c1250tlr_closed
theorem c1250trl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trl.values = true := by
  decide +kernel
theorem c1250trr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trr.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212019) c1250trl c1250trr (by decide +kernel) c1250trl_closed c1250trr_closed
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 4965585207
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c3f4032c0c803dc0f40010000c00c0040fd
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0f3fcbff2f3c83f2cfcb03e
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 4981585207
noncomputable def c1252tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x6afc7782626968e6c706afa39b1c001f1de87800d011a1a16968e6c7000000008025cc046858007c77a161e968e6c70
noncomputable def c1252tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x8dae6cd6f6f9b9b35958dade0d6f6b6b7835bd00046854d475b9b35959580093c740037a0f1d0040094cb477b9b3595
noncomputable def c1252tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 33793) c1252tlll c1252tllr
noncomputable def c1252tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x35a0004498010000b0a000253344b3580011269580001c0800283c7025a5468c735e951a31cd9a5468c734002854702
noncomputable def c1252tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x7aecd6b6a8eb835adaabae0d6b6abe3b35adaaf8e0d6b6a5a524fcd89e9493f3629a524fcd887ae0d6b6a
noncomputable def c1252tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 516778842) c1252tlrl c1252tlrr
noncomputable def c1252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 186488927677) c1252tll c1252tlr
noncomputable def c1252trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xbe60119689abecd639a1d601196887780465a21d6a31de5877a8c7796aebb35ada801ecd6b7aadac77be0af9a8c7796
noncomputable def c1252trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0x10b000240e5737a39c6bdcde8e71981c000903adaa39beca5711a39c61dec77968af9b1de5a28daa39becaf711a39c6
noncomputable def c1252trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 31593457058) c1252trll c1252trlr
noncomputable def c1252trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 10 0xaebde06b5c01d1a1e57007de8795e3af781ad77a5000611e69400184700746858fc01f7a163f5a5000611c034025a4f
noncomputable def c1252trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x1abf7a26e79a5a31737dabe8c5cdf6af4689b9d6968c5cdf1ebe6c6b5e3af9b1ad7aebe6c6b5de968c5cdf
noncomputable def c1252trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 204272769751) c1252trrl c1252trrr
noncomputable def c1252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 162336495167) c1252trl c1252trr
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 153256553322) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 2 6 0xa39c77a31e6cde8468de0011009000), (unpackWindows 19 2 6 0x9736afaeb8eb1ebbe69a57a55a5be31deada8da9581d600d007004000), c1252t⟩
theorem c1252tlll_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tlll.values = true := by
  decide +kernel
theorem c1252tllr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tllr.values = true := by
  decide +kernel
theorem c1252tll_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 33793) c1252tlll c1252tllr (by decide +kernel) c1252tlll_closed c1252tllr_closed
theorem c1252tlrl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tlrl.values = true := by
  decide +kernel
theorem c1252tlrr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tlrr.values = true := by
  decide +kernel
theorem c1252tlr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 516778842) c1252tlrl c1252tlrr (by decide +kernel) c1252tlrl_closed c1252tlrr_closed
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 186488927677) c1252tll c1252tlr (by decide +kernel) c1252tll_closed c1252tlr_closed
theorem c1252trll_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252trll.values = true := by
  decide +kernel
theorem c1252trlr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252trlr.values = true := by
  decide +kernel
theorem c1252trl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 31593457058) c1252trll c1252trlr (by decide +kernel) c1252trll_closed c1252trlr_closed
theorem c1252trrl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252trrl.values = true := by
  decide +kernel
theorem c1252trrr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252trrr.values = true := by
  decide +kernel
theorem c1252trr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 204272769751) c1252trrl c1252trrr (by decide +kernel) c1252trrl_closed c1252trrr_closed
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 162336495167) c1252trl c1252trr (by decide +kernel) c1252trl_closed c1252trr_closed
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 153256553322) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 6213585207
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203f70fd00c80c10000001c0070c1
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c0333fcbff20038c33
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 6229585207
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00c80c1c3040fdc004c0100030000007c01
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33c03cccfffc800e0fcb3f23fc8033
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 6245585207
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f200c80f203f403dc0f70fd33040c1c3040010000c00c007cc1
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc03f03330ccc0fc0fbff200fb3f2f3c83f23fc8033
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 6261585207
noncomputable def c1256tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c0cc30003c0c0f00c0c00000000c0c030030c0
noncomputable def c1256tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff003fc0cff030fc0ccf00f3c003f00cfc0
noncomputable def c1256tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13248) c1256tllll c1256tlllr
noncomputable def c1256tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf01ccc040f01c3c04c301c00040301c0c043301
noncomputable def c1256tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0730c100f04c0c1cfc0400c1c030430c1
noncomputable def c1256tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1256tllrl c1256tllrr
noncomputable def c1256tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c1256tlll c1256tllr
noncomputable def c1256tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc133f043fc1cff040fc10cf0733c13cf070fc1
noncomputable def c1256tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f43f3dcfcf70f3dc0cf4c33d03cf4cf3d
noncomputable def c1256tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c1256tlrll c1256tlrlr
noncomputable def c1256tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cb0cf2333c8c0f2000c800f2c03c80cf2
noncomputable def c1256tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00f8cff2000f80ff200fcb03f230fcb0ff2
noncomputable def c1256tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1256tlrrl c1256tlrrr
noncomputable def c1256tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c1256tlrl c1256tlrr
noncomputable def c1256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50113) c1256tll c1256tlr
noncomputable def c1256trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fec33f8ccfef33fbc0fe003fb00fe303f80cfe
noncomputable def c1256trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cfcffe000cf0ffe30ffbc3fe03ff8cffe
noncomputable def c1256trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197630) c1256trlll c1256trllr
noncomputable def c1256trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333cc0cf3c33ccc0f30c0cc00f3c03cfc0f3
noncomputable def c1256trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcf0ff333fcfc3f300fcf03f330fcc0ff3
noncomputable def c1256trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c1256trlrl c1256trlrr
noncomputable def c1256trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1256trll c1256trlr
noncomputable def c1256trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330fc0c3cc30f0cc3f300fc003cc00f0c03c030f
noncomputable def c1256trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033cff0f0033c3f0f03c3f0f0f33c3f3f0f
noncomputable def c1256trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62223) c1256trrll c1256trrlr
noncomputable def c1256trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c3ccfcf33f0ccf0c33f30cf0333ccccf
noncomputable def c1256trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3ccfcf0ff3c0fcf30f3c33cfccf3f0fcf
noncomputable def c1256trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197583) c1256trrrl c1256trrrr
noncomputable def c1256trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49359) c1256trrl c1256trrr
noncomputable def c1256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1256trl c1256trr
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c1256t⟩
theorem c1256tllll_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tllll.values = true := by
  decide +kernel
theorem c1256tlllr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlllr.values = true := by
  decide +kernel
theorem c1256tlll_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13248) c1256tllll c1256tlllr (by decide +kernel) c1256tllll_closed c1256tlllr_closed
theorem c1256tllrl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tllrl.values = true := by
  decide +kernel
theorem c1256tllrr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tllrr.values = true := by
  decide +kernel
theorem c1256tllr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1256tllrl c1256tllrr (by decide +kernel) c1256tllrl_closed c1256tllrr_closed
theorem c1256tll_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c1256tlll c1256tllr (by decide +kernel) c1256tlll_closed c1256tllr_closed
theorem c1256tlrll_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlrll.values = true := by
  decide +kernel
theorem c1256tlrlr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlrlr.values = true := by
  decide +kernel
theorem c1256tlrl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c1256tlrll c1256tlrlr (by decide +kernel) c1256tlrll_closed c1256tlrlr_closed
theorem c1256tlrrl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlrrl.values = true := by
  decide +kernel
theorem c1256tlrrr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlrrr.values = true := by
  decide +kernel
theorem c1256tlrr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1256tlrrl c1256tlrrr (by decide +kernel) c1256tlrrl_closed c1256tlrrr_closed
theorem c1256tlr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c1256tlrl c1256tlrr (by decide +kernel) c1256tlrl_closed c1256tlrr_closed
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50113) c1256tll c1256tlr (by decide +kernel) c1256tll_closed c1256tlr_closed
theorem c1256trlll_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trlll.values = true := by
  decide +kernel
theorem c1256trllr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trllr.values = true := by
  decide +kernel
theorem c1256trll_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197630) c1256trlll c1256trllr (by decide +kernel) c1256trlll_closed c1256trllr_closed
theorem c1256trlrl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trlrl.values = true := by
  decide +kernel
theorem c1256trlrr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trlrr.values = true := by
  decide +kernel
theorem c1256trlr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c1256trlrl c1256trlrr (by decide +kernel) c1256trlrl_closed c1256trlrr_closed
theorem c1256trl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1256trll c1256trlr (by decide +kernel) c1256trll_closed c1256trlr_closed
theorem c1256trrll_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trrll.values = true := by
  decide +kernel
theorem c1256trrlr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trrlr.values = true := by
  decide +kernel
theorem c1256trrl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62223) c1256trrll c1256trrlr (by decide +kernel) c1256trrll_closed c1256trrlr_closed
theorem c1256trrrl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trrrl.values = true := by
  decide +kernel
theorem c1256trrrr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trrrr.values = true := by
  decide +kernel
theorem c1256trrr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197583) c1256trrrl c1256trrrr (by decide +kernel) c1256trrrl_closed c1256trrrr_closed
theorem c1256trr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49359) c1256trrl c1256trrr (by decide +kernel) c1256trrl_closed c1256trrr_closed
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1256trl c1256trr (by decide +kernel) c1256trl_closed c1256trr_closed
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 12613585207
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc803203f43fd0cc80010c040c000003000f000c1
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf303c30f3c3ccf33fccc330c380333ccc00f
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 12645585207
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc80f20ff433d03f40320304fc00004f000000c00330003d
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c30f003cc0f3c3cf3333cc03300f833e30ccff3
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 15170385227
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3007c0103f40010003000f033001
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fcff2c0c83f2cfcbff2
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 15170385247
noncomputable def c1260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffffcb3f23fc8c3300c80fdc3f40010003c0cc0043f2
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1260t⟩
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  decide +kernel
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 15170385267
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff3fc83f2cfcbff200c80fdc3f40010003c0cc007032
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 15170385327
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0320fc8c33f030001000000c30300fd
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 15170385447
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc3333fcff20fcb3f2ffc803203f70fdc004000f0f0001f007032
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 15170385527
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff033fc3cff00ffc0c3f0f0fc000000fc03c0f003fc
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff000c803f2000040f01003f40ff2
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 15170385587
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f230cc0fd0003c3c0004032
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 17733585207
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f0040fdc3f700100030000004c01
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333ffff20fcb3f23fcbc0e
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 1093593227
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc3f300c80ce0f380010f040cc000000c0f300fd
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 1093593247
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f330cc0f303383fd00c83ce00f40010f040cc000000c0f300fd
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 1093593267
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc330fcc0ce00c800e0f380010f040cc000000c0f300fd
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 1093593327
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0f300010f0430c000030000300cc
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33ccccf30fcc3ce00c83320338c33
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 1093593367
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3ce0cc80ce30cc3fd0f040fd0f3000000300cc0004032
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 1093593467
noncomputable def c1272tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf5dd8440005d776110000000880404c00078ccc470001e3300001e6f201033175de2b00cc3d778acc470f5de2b00cc1e6f8ac0000000040311c0000100c47079be2b311c5d778ac
noncomputable def c1272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2622000a9859888002a61033175dd71711c3d775c5013175dd71711c5d775c50130f5dd7140cc1e6f5c5c47079bd7140005d77631c468001e6940003d77631013079bd7140cc3d775c5
noncomputable def c1272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536902053) c1272tll c1272tlr
noncomputable def c1272trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8e22bbaf17804480003830018bbaf179988cdebc5e8e2337af179988aeebc5e8e2203cf0f800200f3c3e662203cf0f89888000c1e0008000122b11a000048a8e2200030780064debc5e
noncomputable def c1272trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6622bbaef8e388aeebbe30018bbaef8e388cdebbe30008bbaef8c988aeebbe3262337aef8c0024debbe3001937aef8d98880f37d3000003cde4c98880f37d38e2203cdf4d988cdebbe3
noncomputable def c1272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2423569515395) c1272trl c1272trr
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2441823136353) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbaeef5dc0799e6f5dd737ac0038000), (unpackWindows 10 3 5 0x311c0198013188d2388b311262200300020000), c1272t⟩
theorem c1272tll_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tll.values = true := by
  decide +kernel
theorem c1272tlr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tlr.values = true := by
  decide +kernel
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536902053) c1272tll c1272tlr (by decide +kernel) c1272tll_closed c1272tlr_closed
theorem c1272trl_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272trl.values = true := by
  decide +kernel
theorem c1272trr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272trr.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2423569515395) c1272trl c1272trr (by decide +kernel) c1272trl_closed c1272trr_closed
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 2) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2441823136353) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 1093593547
noncomputable def c1273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc3f3033803200383ce0f0400103040fc000003c0ff00fd
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1273t⟩
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  decide +kernel
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 1093593587
noncomputable def c1274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3ce00c80ce30cc0010f040fc000003c0ff00fd
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1274t⟩
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  decide +kernel
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 1096793207
noncomputable def c1275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f303383ce30cc0fd0ff43c1000000100f4032
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1275t⟩
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  decide +kernel
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 1099993207
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ce0f38c3303f403200000010f0400e
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 8783193207
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce0ff40320cc83c1000030000040fd
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c3f330ccf3333ccff3
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 1109593207
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f330cc0ce0f38f3300c80fd0ff400100003000f04332
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 1125593227
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c1c004c013f303cccf30001c330c0c033000c0003000c030ccc
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8c33c0cb3fd00cb0fd3f040fd0ff40fe
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 1125593247
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdcf04fc1c0f4001c004ccc0000c0c3f303c1
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fccc3333cc3f3c3f83fecff403203fb3fe
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 1125593267
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f70fd00f73c13f0703dc004fcc0004c0c0000c0033303c1
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cc0f3c3cc3f3cffb0fe0ffb03e00cb03203f8c33
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 1125593327
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4fcc00043c10c30f0c000000c3030ccc
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33ccccf30fcc3fe00c833203f8c33
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 8808793207
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd0f04c3d00003000004f3d
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f33fcc0cf30ccf330cc80fe0ff8cf3
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 2437441527
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x301000700130070c00003000030003c
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f033b0ce30cc0f23c04032c0cb0f2
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 3717441527
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0ce30cf0f200c80f2033b301c00430100f000003030c00004f01
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 4997441527
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc070010c0403c00000c0c300001
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0ce30cf0f200cb03203c80ce
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 16517441527
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3301c007c010c0403c00000c0c300001
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f033b0ce30cc0f2fc04032c0cb0f2
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 15237441587
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0ce30cc0f30004032000003cf0f03f2
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 2440769207
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3301c004c010c070c000030000300001
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f033b0ce30cc0f200f4032c0cb0f2
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 3720769207
noncomputable def c1290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0ce30cf0f200c80f20338f010c07301000400003030c0c00403d
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1290t⟩
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  decide +kernel
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 5000769207
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0400100000c0c303001
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0ce30cf0f200cb03203c80ce
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 16520769207
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01f004301cc0400100000c0c303001
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f033b0ce30cc0f200f4032c0cb0f2
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 19080769207
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff4ccfd30ff40f3d300f4033d303f403010ff0000010330000000030030c00cf00003d
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0c0fc333f3cfccf0f33f3ccfff30c0cc33ce0ff3800ce003c80cf20c338f033
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 2) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 15247177207
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f43c100f40010000c00f0000c1
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3300fc0ce00c80f20038033
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 21647041467
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2000430100c8cfc00000c003f3cfc
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30cc03f30fc0cef3c8c0ef03b033
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 1173441207
noncomputable def c1296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc3ce30ccf3300c8332000030000040ce
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1296t⟩
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  decide +kernel
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 2456641207
noncomputable def c1297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0ce30cf0f2c0c80f20338f010c07301c004000c0000013004032
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1297t⟩
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  decide +kernel
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 3736641207
noncomputable def c1298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c0ce03cb0f2c33b3013c0700100000010c04032
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1298t⟩
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  decide +kernel
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 5016641207
noncomputable def c1299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f03380f2c3cb0ce00cb3013c0700100000010c07032
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1299t⟩
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  decide +kernel
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 8856641447
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc04c010c04001000003cc0f3001
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0ce30cf0f200cb03203c80ce
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 15256649207
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf013004301cc040010003000f003001
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0ce30cf0f200cb03203c80ce
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 15256657207
noncomputable def c1302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc338c33c3c803203c80ce3c04301cc040010003c00c004c0d
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1302t⟩
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  decide +kernel
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part014
