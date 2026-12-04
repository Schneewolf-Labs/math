import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c1440M : Machine 4 := unpackMachine4 20622701207
noncomputable def c1440tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf303f0c00f30330c000000f0000c300f0c0
noncomputable def c1440tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff003fc0cff00f3c0ff30033c0ccf03f3c0
noncomputable def c1440tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64704) c1440tllll c1440tlllr
noncomputable def c1440tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c70cf1333c7c0f1000c70031303c40cf1
noncomputable def c1440tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc4c3f1f0fc403f1cf3c4fcf1ff3c703f1
noncomputable def c1440tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1440tllrl c1440tllrr
noncomputable def c1440tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262080) c1440tlll c1440tllr
noncomputable def c1440tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc7cff10ffc70ff13cfc7f3f103fc4cff1
noncomputable def c1440tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf7033d30cf7303dfffc7003d0c0f4033d
noncomputable def c1440tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c1440tlrll c1440tlrlr
noncomputable def c1440tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf4cf3df3cf40f3dcccf4f33dfccf70f3d
noncomputable def c1440tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33f7c0fd033f700fd3fcf7ff3d003f4c0fd
noncomputable def c1440tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c1440tlrrl c1440tlrrr
noncomputable def c1440tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1440tlrl c1440tlrr
noncomputable def c1440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1440tll c1440tlr
noncomputable def c1440trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff403fdc0ff4fcfdf33f43cfdcf3f7fcfd
noncomputable def c1440trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff70ffd33ff7f3fd0cff733fd3cff40ffd
noncomputable def c1440trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c1440trlll c1440trllr
noncomputable def c1440trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc38330eccc383032cfff4fffdffff7300e
noncomputable def c1440trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33b30ce3c33bff0e0fc3b3f0e3fc3830ce
noncomputable def c1440trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c1440trlrl c1440trlrr
noncomputable def c1440trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1440trll c1440trlr
noncomputable def c1440trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff38f3cefcf3833cecf338fcceff33b33ce
noncomputable def c1440trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0cccc3f330cc0c33ff3bffce3000fc0c3
noncomputable def c1440trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c1440trrll c1440trrlr
noncomputable def c1440trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fffc3ff33fffccfff03fcccff30fffcf3ff0cfccf3ff00fccfc3f3f0cc03f30cfcc0ff
noncomputable def c1440trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246723) c1440trrl c1440trrr
noncomputable def c1440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1440trl c1440trr
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1440t⟩
theorem c1440tllll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tllll.values = true := by
  decide +kernel
theorem c1440tlllr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlllr.values = true := by
  decide +kernel
theorem c1440tlll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64704) c1440tllll c1440tlllr (by decide +kernel) c1440tllll_closed c1440tlllr_closed
theorem c1440tllrl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tllrl.values = true := by
  decide +kernel
theorem c1440tllrr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tllrr.values = true := by
  decide +kernel
theorem c1440tllr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1440tllrl c1440tllrr (by decide +kernel) c1440tllrl_closed c1440tllrr_closed
theorem c1440tll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262080) c1440tlll c1440tllr (by decide +kernel) c1440tlll_closed c1440tllr_closed
theorem c1440tlrll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlrll.values = true := by
  decide +kernel
theorem c1440tlrlr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlrlr.values = true := by
  decide +kernel
theorem c1440tlrl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c1440tlrll c1440tlrlr (by decide +kernel) c1440tlrll_closed c1440tlrlr_closed
theorem c1440tlrrl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlrrl.values = true := by
  decide +kernel
theorem c1440tlrrr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlrrr.values = true := by
  decide +kernel
theorem c1440tlrr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c1440tlrrl c1440tlrrr (by decide +kernel) c1440tlrrl_closed c1440tlrrr_closed
theorem c1440tlr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1440tlrl c1440tlrr (by decide +kernel) c1440tlrl_closed c1440tlrr_closed
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1440tll c1440tlr (by decide +kernel) c1440tll_closed c1440tlr_closed
theorem c1440trlll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trlll.values = true := by
  decide +kernel
theorem c1440trllr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trllr.values = true := by
  decide +kernel
theorem c1440trll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c1440trlll c1440trllr (by decide +kernel) c1440trlll_closed c1440trllr_closed
theorem c1440trlrl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trlrl.values = true := by
  decide +kernel
theorem c1440trlrr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trlrr.values = true := by
  decide +kernel
theorem c1440trlr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c1440trlrl c1440trlrr (by decide +kernel) c1440trlrl_closed c1440trlrr_closed
theorem c1440trl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1440trll c1440trlr (by decide +kernel) c1440trll_closed c1440trlr_closed
theorem c1440trrll_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trrll.values = true := by
  decide +kernel
theorem c1440trrlr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trrlr.values = true := by
  decide +kernel
theorem c1440trrl_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c1440trrll c1440trrlr (by decide +kernel) c1440trrll_closed c1440trrlr_closed
theorem c1440trrr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trrr.values = true := by
  decide +kernel
theorem c1440trr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246723) c1440trrl c1440trrr (by decide +kernel) c1440trrl_closed c1440trrr_closed
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1440trl c1440trr (by decide +kernel) c1440trl_closed c1440trr_closed
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 2) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 20686701207
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x75dc014eea400280029a5015c014eea6ee5000299d000028d1a54ae5000299d5614000a674000468d28100000008a040000a6d281015200004000000000100728e00004030a38000100000a01468e00000053695
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x57005155372b0000142c05700028cf75dc000142eeeb800274e562e0009d3b177000050b2b94000b1180028053736000a28d1cd9585000038272b0014eea6ee50000382000a0001228aeb800274e
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3399198522281) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xa3400a601440010000), (unpackWindows 12 3 5 0x72b0ac5eeeb95d7c5dcebb80572b0abb9457280028000), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 2) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3399198522281) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 20878701207
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3d00c40f10fc7f003303c000000c003c03cc0
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0ff33fc00f303c30cc0e3c38c323cf40fd3cc8cce
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 21006701207
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf40f10fc4c3d3303cc00003c00fc00031
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff303c30f03f3c38cce30c8f32303b003
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 21262701207
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333d00cf4333d0c0f403f10cfc7303d000c43cc03f30030c000000f0003c3000cf1
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33ff00fcc33f333ccfcce303ccc03f3c338330e0c338ccfd303f40cfd0c0c83cce
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 21326701207
noncomputable def c1445tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc03cf03f3c00cf00fcc0ff30333c00f300f0c0fc30030c000000f000cc3033cc0
noncomputable def c1445tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff1fcfc40ff1ccfc403f10cfc4f3f13f3c43cf1cf3c400313ff03ffc0033c7fcf1
noncomputable def c1445tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212928) c1445tlll c1445tllr
noncomputable def c1445tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3d33cf7cf3dfccf7333d3ccf40f3df0cf4033d30cf4303d3ffc7fff1cc0f4333d
noncomputable def c1445tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4c3fd3f3f43cfdcf3f7fcfd333f7c0fd033f400fd3fcf7ff3d303f7ccfd
noncomputable def c1445tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c1445tlrl c1445tlrr
noncomputable def c1445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1445tll c1445tlr
noncomputable def c1445trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330ecc0cb300effff73ffd3fff43032f3ff40ffd33ff4f3fd0cff733fdfcff43ffd
noncomputable def c1445trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33bfcce0f338f0cefc33b3cce0c338ff0effc383f0e3cc3bf30ecfc3b30ce
noncomputable def c1445trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c1445trll c1445trlr
noncomputable def c1445trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff330fcfc3f3333ccc0f3f03cfccf3fff3b3fce3ff3bf3ceccf38f3ce0ff38c033
noncomputable def c1445trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fffcfff30ffcccfff33ffc3ff303fccf3ff3cfcc33f300ffc03ff0cffc0ff
noncomputable def c1445trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249843) c1445trrl c1445trrr
noncomputable def c1445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c1445trl c1445trr
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c1445t⟩
theorem c1445tlll_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tlll.values = true := by
  decide +kernel
theorem c1445tllr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tllr.values = true := by
  decide +kernel
theorem c1445tll_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212928) c1445tlll c1445tllr (by decide +kernel) c1445tlll_closed c1445tllr_closed
theorem c1445tlrl_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tlrl.values = true := by
  decide +kernel
theorem c1445tlrr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tlrr.values = true := by
  decide +kernel
theorem c1445tlr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c1445tlrl c1445tlrr (by decide +kernel) c1445tlrl_closed c1445tlrr_closed
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1445tll c1445tlr (by decide +kernel) c1445tll_closed c1445tlr_closed
theorem c1445trll_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445trll.values = true := by
  decide +kernel
theorem c1445trlr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445trlr.values = true := by
  decide +kernel
theorem c1445trl_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c1445trll c1445trlr (by decide +kernel) c1445trll_closed c1445trlr_closed
theorem c1445trrl_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445trrl.values = true := by
  decide +kernel
theorem c1445trrr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445trrr.values = true := by
  decide +kernel
theorem c1445trr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249843) c1445trrl c1445trrr (by decide +kernel) c1445trrl_closed c1445trrr_closed
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c1445trl c1445trr (by decide +kernel) c1445trl_closed c1445trr_closed
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 21518701207
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf40fd30f40f10fc433dff03cc03f03f000003c003300031
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fc3cf3f3ccfcfcec0ccf0e3cc8c0e333b333
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 21582701207
noncomputable def c1447tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7fc000c40f13303cc00003c00fc00fc0
noncomputable def c1447tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3dfcf40fd30f7c3d0fc4ff1ffc433d
noncomputable def c1447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1447tll c1447tlr
noncomputable def c1447trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333bc0e3c3bf0e30c8f320ff4ffdfff4c0e
noncomputable def c1447trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcccf0f33f3bfcec0cf3f3
noncomputable def c1447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1447trl c1447trr
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1447t⟩
theorem c1447tll_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tll.values = true := by
  decide +kernel
theorem c1447tlr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tlr.values = true := by
  decide +kernel
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1447tll c1447tlr (by decide +kernel) c1447tll_closed c1447tlr_closed
theorem c1447trl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447trl.values = true := by
  decide +kernel
theorem c1447trr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447trr.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1447trl c1447trr (by decide +kernel) c1447trl_closed c1447trr_closed
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 21838701207
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fd30f4ff1ffc7c3d0fc4cf1f3c40310003c00c0c73f1
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f3338c32f038ffd0ff73fdfff7cce
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 21902701207
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fd30f4ff1ffc7c3d0fc4cf1f3c40310003c00c0c73f1
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f3338c32f038ffd0ff73fdfff7cce
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 21966701207
noncomputable def c1450tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c40310000c00f003031
noncomputable def c1450tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f403dcfc4ff1ffc703d
noncomputable def c1450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1450tll c1450tlr
noncomputable def c1450trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0efff403230cb3fd33f7cfd0ff4ffd
noncomputable def c1450trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fffce333bcce3f3b003
noncomputable def c1450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1450trl c1450trr
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1450t⟩
theorem c1450tll_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tll.values = true := by
  decide +kernel
theorem c1450tlr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tlr.values = true := by
  decide +kernel
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1450tll c1450tlr (by decide +kernel) c1450tll_closed c1450tlr_closed
theorem c1450trl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450trl.values = true := by
  decide +kernel
theorem c1450trr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450trr.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1450trl c1450trr (by decide +kernel) c1450trl_closed c1450trr_closed
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 22158701207
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdf0f40fd00f4ff1ffc4c3df3c40f133c7c000000c0000c43f1
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f3338c0ef03bffd0ff4ffd30cbcce
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 22222701207
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd30f4ff1ffc7c3df3c7c3133c40310003c0030c43f1
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f333bc32f03bffd0ff4ffd30cbcce
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 22478701207
noncomputable def c1453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c40310000c00f003031
noncomputable def c1453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f403dcfc4ff1ffc703d
noncomputable def c1453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1453tll c1453tlr
noncomputable def c1453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bffd30cb3fd33f7cfd0ff4ffd
noncomputable def c1453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fffce333bcce3f3b033
noncomputable def c1453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1453trl c1453trr
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1453t⟩
theorem c1453tll_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tll.values = true := by
  decide +kernel
theorem c1453tlr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tlr.values = true := by
  decide +kernel
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1453tll c1453tlr (by decide +kernel) c1453tll_closed c1453tlr_closed
theorem c1453trl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453trl.values = true := by
  decide +kernel
theorem c1453trr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453trr.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1453trl c1453trr (by decide +kernel) c1453trl_closed c1453trr_closed
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 22542701207
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40fdc3f4c3d3fc7ff1f0f43f133c7cf1c0c4000f00003130c73f1
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ffff3bcce3f3b033f038c32f0c8ffd0ff73fdfff4cce
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 22606701207
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03f70fd30f4ff1ffc7c3d0fc4cf1f3c40310003c00c0c73f1
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0ccfceff3b03f3338c32f038ffd0ff73fdfff7cce
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 22798701207
noncomputable def c1456tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7fc000c40f13303cc00003c00fc00fc0
noncomputable def c1456tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3dfcf40fd30f7c3d0fc4ff1ffc433d
noncomputable def c1456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1456tll c1456tlr
noncomputable def c1456trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333bc0e3c3bf0e30c8f320ff4ffdfff4c0e
noncomputable def c1456trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcccf0f33f3bfcec0cf3f3
noncomputable def c1456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c1456trl c1456trr
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1456t⟩
theorem c1456tll_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tll.values = true := by
  decide +kernel
theorem c1456tlr_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tlr.values = true := by
  decide +kernel
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1456tll c1456tlr (by decide +kernel) c1456tll_closed c1456tlr_closed
theorem c1456trl_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456trl.values = true := by
  decide +kernel
theorem c1456trr_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456trr.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c1456trl c1456trr (by decide +kernel) c1456trl_closed c1456trr_closed
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 23054701227
noncomputable def c1457tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc333ccc003300c0003000f003c0c
noncomputable def c1457tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f73f13fc7ff130c7c31ff30031c0c43f1
noncomputable def c1457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1457tll c1457tlr
noncomputable def c1457trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ffdfff4c32f3f43fd03f70fd33f73fd
noncomputable def c1457trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffffcec0ff0ff333bccef3c8ff2ffc8fce
noncomputable def c1457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1457trl c1457trr
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1457t⟩
theorem c1457tll_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tll.values = true := by
  decide +kernel
theorem c1457tlr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tlr.values = true := by
  decide +kernel
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1457tll c1457tlr (by decide +kernel) c1457tll_closed c1457tlr_closed
theorem c1457trl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457trl.values = true := by
  decide +kernel
theorem c1457trr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457trr.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1457trl c1457trr (by decide +kernel) c1457trl_closed c1457trr_closed
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 23054701247
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303dcc0f403f13cfc7f3f1fc030003100000f0003c033c031
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03ff00fff0f20c33bf0ce0c3cb30f2f03f43032cc0c8f0f2
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 23054701327
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccec0fcc3230f40fd33cbc0c00c400c0003c0030303f1
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 23054701347
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec0fc0fd30c8cf200c43f10003c00f030c3d
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 23054701387
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc03fc0fc0ce03c8cf233380fd0fc4c3df030000f000c0c00c4c32
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 23054701427
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7ffc00c7c3c0003c00f3f03f1
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3338fcec0ffcf23fc8c323ff7ffd33cbff2
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 23054701447
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7c3d0fc4c3d03f7ffc00c7c3c0003c00f3f3c31
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcfceffc8ccec0fccf2f3c8c323ff7ffdf0c8ff2
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 23054701467
noncomputable def c1464tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x28aca04000262b281016698a6af2759a629abc00000008a067598002abc016628a6af275380001000000000040005380001000166000aaf27598a29abc
noncomputable def c1464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b3aa6298cd01660145356b3a8a298cd000a98a6334b3aa6298cdacea000a2740028a298cd000114c5654002800289d2cea000a274b3a8a298cd
noncomputable def c1464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 333205) c1464tll c1464tlr
noncomputable def c1464trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2805162e000b14c58bab3a80516262ceb14c589ab3ac5316262cea0000e2ab3a800038a016714c5356759c5314d5000a0000e28b3a8051626
noncomputable def c1464trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5626297c79d5898a5f1e75600027c7015828a5f1e7560a297c72ceb14be6cab3ac52f9b22cea013e6cab3a804f9b2000b14be6c805600027c7
noncomputable def c1464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671414706) c1464trl c1464trr
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704084899029) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x229880514c5228a40010000), (unpackWindows 6 3 5 0x2b3a96759d6602cc0028000), c1464t⟩
theorem c1464tll_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tll.values = true := by
  decide +kernel
theorem c1464tlr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tlr.values = true := by
  decide +kernel
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 333205) c1464tll c1464tlr (by decide +kernel) c1464tll_closed c1464tlr_closed
theorem c1464trl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trl.values = true := by
  decide +kernel
theorem c1464trr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trr.values = true := by
  decide +kernel
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671414706) c1464trl c1464trr (by decide +kernel) c1464trl_closed c1464trr_closed
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704084899029) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 23054701527
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc43fc3ff3ffcf0f0cfc0003c000f03cfc
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcfcec0ff0ff33c8ff230f40fd30c8cce
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 23054701547
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43f130f40fdf3f3ffc0003c00f0f0031
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3f3b03fc3fcff23ff4c3233c8cce
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 23054701567
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccec0fc0fd30c8cf200c43f10003c00f0f0c3d
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 23054701587
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4c3200c43f130f7cfc3ff3c3c0003c0033f3ffc
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffcfffc3fccff0ffcfcec0fccce0fc8ff20f380ff
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 24462701207
noncomputable def c1469tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70310003c0000c4cf1
noncomputable def c1469tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7c3dffc703d30f40fd
noncomputable def c1469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1469tll c1469tlr
noncomputable def c1469trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f38ccef338c32cff4ffdfff7c0e
noncomputable def c1469trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcfc3c00ccc3f30ffc3
noncomputable def c1469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1469trl c1469trr
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1469t⟩
theorem c1469tll_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tll.values = true := by
  decide +kernel
theorem c1469tlr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tlr.values = true := by
  decide +kernel
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1469tll c1469tlr (by decide +kernel) c1469tll_closed c1469tlr_closed
theorem c1469trl_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469trl.values = true := by
  decide +kernel
theorem c1469trr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469trr.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1469trl c1469trr (by decide +kernel) c1469trl_closed c1469trr_closed
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 24526701207
noncomputable def c1470tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c7c000000c0000c70f1
noncomputable def c1470tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230c8ffd0ff73fdfff70fd33f7c3dc0f4c3d03f7cfd
noncomputable def c1470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1470tll c1470tlr
noncomputable def c1470trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00cfce0f3b3ceff3b0ce333bc0ec038c0e033bcce
noncomputable def c1470trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff00ff03fc3ff3c33f0fcc3c30ccc30f0ffc3
noncomputable def c1470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1470trl c1470trr
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1470t⟩
theorem c1470tll_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tll.values = true := by
  decide +kernel
theorem c1470tlr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tlr.values = true := by
  decide +kernel
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1470tll c1470tlr (by decide +kernel) c1470tll_closed c1470tlr_closed
theorem c1470trl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470trl.values = true := by
  decide +kernel
theorem c1470trr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470trr.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1470trl c1470trr (by decide +kernel) c1470trl_closed c1470trr_closed
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 25102701207
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d0003c0000c7c3d
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3fcf03fc3fcfcefff4c323338cf3
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 25166701207
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fdf0f40fd33f7ff1cfc4ff1c0c4000f0000310fc4c3d
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3fcccf3f3cfff3ff3bcce3f3bc0efff4c32333b033
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 85101287
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c303f4c3233380310fc400c0003c000c30c3d
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 149101287
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3333800330c8c3d03f4c0e0fc403103c400c0003c000c3003d
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 213101287
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce030c0fd30c800e00c43f10003c000c30c3d
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 405101287
noncomputable def c1476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33cc8cce03f4c3d3cf4c3200c7cc00c303000003c00fc003f1
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1476t⟩
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  decide +kernel
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 597101287
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0030c0cf3203f4c323338c3d00c43f1f300000f003f000c30f3d
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 725101287
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1c3c4cf1c0c4f0c00c40f10c3300c3033c000000c00003330c
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cc0f3f33bc0e333803330c80fdc3f703d3fc403d30f4c0e
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 789101287
noncomputable def c1479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0fd30c8cce00c43f10003c000c30c3d
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1479t⟩
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  decide +kernel
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 853101287
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303ccc0e03f4c3233380310fc400c0003c000c30c3d
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 1237101287
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f330c8cce3f383f130f430c0003c0000c40fd
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 85101387
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cc8cce03f4c3d3cf4c3200c7cc00c303000003c00fc003f1
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 213101387
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f1003030c00c7f003303c000000c003c03cc0
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33380033cc8c0e3c3803230c8f3d30f433d03f4332
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 405101387
noncomputable def c1484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333800330c8f3d03f4f320fc430c00c7f000003c00f300c3d
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  decide +kernel
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 469101387
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333800330c8f3d03f4f320fc430c00c7f000003c00f300c3d
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 533101387
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc400c0c300313c03f000000c00f003cc0
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0e3c38cce00c8c3230f4f3d03f4f32
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 597101387
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333800330c8f3d03f4f320fc430c00c7f000003c00f300c3d
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 725101387
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c400c0c300313c03f000000c00f003cc0
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0e3c38cce03f4c3200f4c3d3cf4f32
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 853101387
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333803330c8f3d03f4f320fc430c00c7f000003c00f300c3d
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 1109101387
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10c3003103c7cc00003c00fc0000c
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf0e3338f323cf40fd30c8c0e
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 1237101387
noncomputable def c1491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d0c300310fc7cc00003c00fc03fc0
noncomputable def c1491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303cccce03f4c323cc8fce
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1491t⟩
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  decide +kernel
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 149101487
noncomputable def c1492tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31ccf0f3cfcf3c3c0003c0030f033c
noncomputable def c1492tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dffc703d30f73f133c7cf10fc4ff1
noncomputable def c1492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1492tll c1492tlr
noncomputable def c1492trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e3ff7ffd30c83fdc3f4cfdf3f73fd
noncomputable def c1492trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0fc03f338fceff38cc3
noncomputable def c1492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1492trl c1492trr
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1492t⟩
theorem c1492tll_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tll.values = true := by
  decide +kernel
theorem c1492tlr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tlr.values = true := by
  decide +kernel
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1492tll c1492tlr (by decide +kernel) c1492tll_closed c1492tlr_closed
theorem c1492trl_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492trl.values = true := by
  decide +kernel
theorem c1492trr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492trr.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1492trl c1492trr (by decide +kernel) c1492trl_closed c1492trr_closed
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 213101487
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf7f0f100fc430f1000c400f13c3c7f03c0c0f0f03c3c00000000c0033000000f0033c
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c33c00ff0030c338f00efc03830033003bc0320c0c800fdf00f4303d300c8300e
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 533101487
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc30c38cce30c8f3d03f4f320fc433c00c7f000003c00f300c3d
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 789101487
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f40310003c000cf03f1
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccfce33ccc320ff4ffdfff4cce
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 853101487
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdf0f43f130f40fdfcf033c3cf0c3c0003c00f0f0031
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cffcef0cfcf3f33bc0e3338c323ff7ffdf0c8fce
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 1173101487
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ff0033c00c7f000003c000c03cc0
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f38fce33ccf323cf40fd30c8cce
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 85101587
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33cc8cce03f4c3d3cf4c3200c403c0cf3f000003c00f3003f1
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 149101587
noncomputable def c1499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf403103c43f1f30003c0003c00fc0033c
noncomputable def c1499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33038f0e3338c320cf4f3d03f4f32
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1499t⟩
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tl.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tr.values = true := by
  decide +kernel
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 213101587
noncomputable def c1500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c30e3338f3203f4c320038c3d00c43f1f300000f003f000cf0f3d
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1500t⟩
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  decide +kernel
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 405101587
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33cc8cce03f4c3d3cf4c3200c7cc00cf03000003c00fc003f1
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 533101587
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc433c00c40f13303cc00003c00fc0003c
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0e3c38cce30c83320cf4f3d03f4f32
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 597101587
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0030c0cf3203f4c323338c3d00c43f1f300000f003f000cf0f3d
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 789101587
noncomputable def c1504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33380f330c8f3d03f4f320fc433c00c7f000003c00f300c3d
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  decide +kernel
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 853101587
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc433c00c7cc00003c00fc0003c
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf0e3338f323cf40fd30c8c0e
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 1109101587
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33380f330c8f3d03f4f320fc433c00c7f000003c00f300c3d
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 1237101587
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc433c00c7cc00003c00fc03fc0
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfce03ccf323cf40fd30c8cce
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 1310701367
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f333800f33c80fd30c8c0e0fc40310cc40c00003c00f030c3d
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 1310701567
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0c3cc3230f40fd33c80310cc40c00003c00f0f03f1
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 2590701207
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f30c8c0e33383f130f40310003c0003c40fd
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 3870701267
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f703d30f4ff10fc73f100f70f1c0c40f130300003003c0000c4cf1
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f0c3f30fc03fcce003cc0ff03b0f23038c3200cb03203c8cce
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 5278701207
noncomputable def c1512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f030c00f3338c32303800330f43f100f40310003c0003c40fd
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1512t⟩
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  decide +kernel
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 5342701207
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0fc403d30f40310000c00f0000f1
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0c3003ccce30c800e3038003
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 5534701207
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f33380c330c8f3d03f4f320fc7cc000c43000003c00fc00c3d
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 5918701207
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc3233380f30fc4c3d0003c0000c40fd
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 5982701207
noncomputable def c1516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c3c0333038cce03ccc3d03f40310003c000fc4c32
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1516t⟩
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  decide +kernel
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 7710701207
noncomputable def c1517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0c3cc323cf40fd3cc80310fc7f000003c00f300c3d
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1517t⟩
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  decide +kernel
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 8990701207
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0c3cc323cf40fd3cc80310fc7f000003c00f300c3d
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 10270701207
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf403103c43f13c03f000000c00f003cc0
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf0e333800f30c8f323cf40fd00c8c0e
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 11614701207
noncomputable def c1520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f333800330c8f3d03f4f320fc7cc000c43000003c00fc00c3d
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1520t⟩
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  decide +kernel
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 11742701207
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3d00c40f10fc7f003303c000000c003c03cc0
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f3c38cce000c3323cc80323cf40fd30c8c0e
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 11934701207
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f3cc80fd30c8cce30f40310fc7f000003c00f300f3d
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 11998701207
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f3cc80fd30c8cce30f40310fc7f000003c00f300f3d
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 12382701207
noncomputable def c1524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc30f3cc80fd30c8cce30f40310fc7f000003c00f300f3d
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1524t⟩
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  decide +kernel
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 15390701207
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdf0f7ff130f40fd0fc4cf1f3c40310003c00f0c4ff1
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fffce30fc33ff33bc0e3338c323ff7ffdf0c8fce
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 16670701367
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfcc0e30c8cf233383f130f7c0c0003c0000c40fd
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 16670701567
noncomputable def c1527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0cfc0fd30c8cf200c43f10003c00f0f0c3d
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1527t⟩
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  decide +kernel
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 18078701207
noncomputable def c1528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70310003c0000c4cf1
noncomputable def c1528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdc0f4c3df0f70fd
noncomputable def c1528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1528tll c1528tlr
noncomputable def c1528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc33f3bfcef00cccefff4c32f03bcce
noncomputable def c1528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3f3f0ffc330fc33f
noncomputable def c1528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1528trl c1528trr
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1528t⟩
theorem c1528tll_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tll.values = true := by
  decide +kernel
theorem c1528tlr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tlr.values = true := by
  decide +kernel
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1528tll c1528tlr (by decide +kernel) c1528tll_closed c1528tlr_closed
theorem c1528trl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528trl.values = true := by
  decide +kernel
theorem c1528trr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528trr.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1528trl c1528trr (by decide +kernel) c1528trl_closed c1528trr_closed
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 18142701207
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd300cbc03d00fc4c03d0c0f430f13c3c4f000000033000000c7f0f1
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03f00cfc303ffc00c30c33c0fc30ce0c00cf00e0c0c8c00efc038f003
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 18718701207
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f43f10003c0000c4c3d
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf33fcccce3ff7ffd30c8fce
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 18782701207
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc323ff7cfd0ff7ffd03f4c3df0f40310003c000fc4cfd
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffff330fc33ff3cfc3333ccfce333bcceff38ff3
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 20510701367
noncomputable def c1532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7f0c00c43310303cc00003c00fc03c0c
noncomputable def c1532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3038cce00fcf323cf40fd30c8cf2
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tl.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532tr.values = true := by
  decide +kernel
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 20510701567
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331f0f3f3c00c40c00003c00fc03cc0
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccf23338c3230f4f3d03f4f32
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 23070701247
noncomputable def c1534tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0xc744002445c9ebc0023844001efb63c4c662c000040000000000400121c00004000a2c0000400001cb98343c
noncomputable def c1534tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0xa28800012090000b8d0a015e7000012090eb6c488594cf6dcba99045b6dedc9904b79d056c15400000020a01
noncomputable def c1534tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1006115260628) c1534tlll c1534tllr
noncomputable def c1534tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x9ebc895567188cc0022e2d0e681174e61a2881112a253824002221d4424002221d5e701112a2500140022e2d
noncomputable def c1534tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0xb73103d8f715b08bd8c721cf808a09f59b7310398ee95310002669153101177ecd0e7ac5f96d90ea4bbfa711
noncomputable def c1534tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 13693573489289) c1534tlrl c1534tlrr
noncomputable def c1534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 18291221) c1534tll c1534tlr
noncomputable def c1534trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0xa2c41114056001411730365eac11140560014000160a44240000e020000c0f0e020001b130e0288cc000160a
noncomputable def c1534trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 8 0x534c117b0fe991c8a0ace6991c8a0acf6001ec5f6ca6001d235526a001e4655a7ac13c1115e82c13d03974be
noncomputable def c1534trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 3615288871006) c1534trll c1534trlr
noncomputable def c1534trr : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x5b09edc838fcf81cba833f0ea4bd8bf4fb731056ab1f9ebc8a072afc7448a07ac70e7ac48cb2f0002fb6261fb79dd41b7820000b981e17858c117a3625b6eb55cf32cf6eb55cf32858d03db9463d2cbd8917e0e681246a9f
noncomputable def c1534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1011167115018) c1534trl c1534trr
noncomputable def c1534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 3857954377218) c1534tl c1534tr
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 2 7 0xb17dedc2f61056b12103d72e9039bed81242280b98045c1110008000), (unpackWindows 23 2 7 0x2de7858f3e0cf6d6dbc74704fb7314c45b0a2339ebc3ad0ea68a20e7979c0e6910938240070014000), c1534t⟩
theorem c1534tlll_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tlll.values = true := by
  decide +kernel
theorem c1534tllr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tllr.values = true := by
  decide +kernel
theorem c1534tll_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1006115260628) c1534tlll c1534tllr (by decide +kernel) c1534tlll_closed c1534tllr_closed
theorem c1534tlrl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tlrl.values = true := by
  decide +kernel
theorem c1534tlrr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tlrr.values = true := by
  decide +kernel
theorem c1534tlr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 13693573489289) c1534tlrl c1534tlrr (by decide +kernel) c1534tlrl_closed c1534tlrr_closed
theorem c1534tl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 18291221) c1534tll c1534tlr (by decide +kernel) c1534tll_closed c1534tlr_closed
theorem c1534trll_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534trll.values = true := by
  decide +kernel
theorem c1534trlr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534trlr.values = true := by
  decide +kernel
theorem c1534trl_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 3615288871006) c1534trll c1534trlr (by decide +kernel) c1534trll_closed c1534trlr_closed
theorem c1534trr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534trr.values = true := by
  decide +kernel
theorem c1534tr_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1011167115018) c1534trl c1534trr (by decide +kernel) c1534trl_closed c1534trr_closed
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 3857954377218) c1534tl c1534tr (by decide +kernel) c1534tl_closed c1534tr_closed
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 23070701327
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4c0c3c33cc00003c00fc0000c
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f23338c3230f4f3d03f4f32
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 23070701347
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf403103c43f1f300c0c0003c00fc00f0c
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf0e333803f3cc80f23cf40fd30c8c0e
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 23070701387
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4f0c00c7cc00003c00fc00c0c
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccce00fcf323cf40fd30c80f2
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 23070701427
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0f23338c323cf40fd3cc83f13cf0031f300000f003f0030f0c3d
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 23070701447
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fc033ffc0383032033c830ce0c0f4f0f100fc4333c00000f000000c400fd
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 2) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 23070701527
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf3f03fc03f0f3cfcf0cfc30f03c0ff03f000003c00f303c3c
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3833f3fc80f233c8cce30c8f3d03f43f100c433130f4f32
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 23070701547
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0f23338c323cf40fd3cc83f13cf0031f300000f003f0030f0c3d
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 23070701587
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310fc4f3c33f0ffcf303fc00003c00fc00c3c
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffccce3f3833f3cc80f23cf40fd30c83f2
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 24542701207
noncomputable def c1543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4f3d00f40f10fc4c3df303f003303c000000c003c00031
noncomputable def c1543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc0033c38cce030c00e303833200c8c323cc830e
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1543t⟩
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tl.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tr.values = true := by
  decide +kernel
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 24734701207
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f33380c330c8f3d03f4f320fc7cc000c43000003c00fc00c3d
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 101101287
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f1000c7c03100fc4f00c0000300003c003f00c
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c003cc0c830fefc3fbc0fd0c0f7303d003f43032
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 165101287
noncomputable def c1546tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc403f1c0fc7c3f1fc030003100000f0003c0330031
noncomputable def c1546tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000c30fecc3fbf0fec03f7c0fd0c0f7303d003f43032
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1546t⟩
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tl.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tr.values = true := by
  decide +kernel
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 229101287
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f1f0fc4f3f100fc700f1f03c703f1c00c7f00c000c4f0000000030003c03000f1
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3fbc0030c3f8303ecc0fb30fec00cb00fdf03f7303dc00f4303d003f43032
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 293101287
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f1fcfc403f1c0fc7c3f1fc030003100000f0003c0330031
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30003f000f30fefc3f80003f03f43032cc0f400fdc03f430fe
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 421101287
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000c00fd0c0c830fe000c403f100000f0003c030303d
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
