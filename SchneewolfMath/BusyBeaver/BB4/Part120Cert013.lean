import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c1340M : Machine 4 := unpackMachine4 12268953277
noncomputable def c1340tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc0fcf00cfc0f3f03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c1340tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f83ffd000f80c3e0f3f433fd0ff3000c10c3f40ffd
noncomputable def c1340tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1340tll c1340tlr
noncomputable def c1340trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300f3303c3f3303fccc00f0f0cc333330ff8cffe0c0cc0f33
noncomputable def c1340trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3c03cfccf3c0fcfcfc3f30cf30c3f330f33c3f3ccf
noncomputable def c1340tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211983) c1340trl c1340trr
noncomputable def c1340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c1340tl c1340tr
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1340t⟩
theorem c1340tll_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tll.values = true := by
  decide +kernel
theorem c1340tlr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tlr.values = true := by
  decide +kernel
theorem c1340tl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1340tll c1340tlr (by decide +kernel) c1340tll_closed c1340tlr_closed
theorem c1340trl_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trl.values = true := by
  decide +kernel
theorem c1340trr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340trr.values = true := by
  decide +kernel
theorem c1340tr_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211983) c1340trl c1340trr (by decide +kernel) c1340trl_closed c1340trr_closed
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 2) c1340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c1340tl c1340tr (by decide +kernel) c1340tl_closed c1340tr_closed
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 12268953457
noncomputable def c1341tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f03ff00c3f03f30000c0f0300ccc033f0
noncomputable def c1341tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f430fd3c3f4f33d0fff000c13c0f4ff3d
noncomputable def c1341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c1341tll c1341tlr
noncomputable def c1341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c03cf0cf3c30cf00c3c0f0f0f33c03f3030cc0f33000f8f3fd03ff4fffd0c0cc0ff3
noncomputable def c1341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c1341tl c1341tr
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1341t⟩
theorem c1341tll_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tll.values = true := by
  decide +kernel
theorem c1341tlr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tlr.values = true := by
  decide +kernel
theorem c1341tl_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c1341tll c1341tlr (by decide +kernel) c1341tll_closed c1341tlr_closed
theorem c1341tr_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341tr.values = true := by
  decide +kernel
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 2) c1341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c1341tl c1341tr (by decide +kernel) c1341tl_closed c1341tr_closed
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 12268953477
noncomputable def c1342tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf9ae5f50003c24acd87a775cd7320003c9597d4000e3ae5f51e9dd730cc8001a01d7321e9d8070cc80000000060089380001807a770cc3321e9dc335cc8
noncomputable def c1342tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1de01d5398077c3354e600080001238077c24a4e601df5929398ef48e19aed3bd39866bb40004959a9d0000000c8040448003a9d00003ae6ad4ef4e6b9aed
noncomputable def c1342tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1030008024) c1342tll c1342tlr
noncomputable def c1342trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x801d649c077c33592701de01c249c077c33092701df5cc249c0000eb26930001092ac7c000573538301120000e0c0002b3538300012558e0c000564ab1f
noncomputable def c1342trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef48eb98573bd39ae615cef480038573bd2386615cef4e619857000e38494fc003e61253f3bd2384b6acef4e612dab3bd39acb6ac003e6b253f
noncomputable def c1342tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32169482535) c1342trl c1342trr
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32169481446) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x335c8eb9cc3238664acd735866a01d735966121c255cc21980070ac9509280018000), (unpackWindows 6 3 5 0x779de90112001c0020000), c1342t⟩
theorem c1342tll_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tll.values = true := by
  decide +kernel
theorem c1342tlr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tlr.values = true := by
  decide +kernel
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1030008024) c1342tll c1342tlr (by decide +kernel) c1342tll_closed c1342tlr_closed
theorem c1342trl_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342trl.values = true := by
  decide +kernel
theorem c1342trr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342trr.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32169482535) c1342trl c1342trr (by decide +kernel) c1342trl_closed c1342trr_closed
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 2) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32169481446) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 14828953277
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc03ec0f8c3303070c100c3c303330cfd
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 14828953477
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0cfc3e30cc3fff3f40c133f4cfc00c3c30f3f003e
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 16108953217
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff00f8c330304030f0c0cfd
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 17389113217
noncomputable def c1346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bcc133f7cfd03070c100c3030f0c0cc1
noncomputable def c1346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc33c0f8cfef3fbc3f
noncomputable def c1346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1346tl c1346tr
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1346t⟩
theorem c1346tl_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tl.values = true := by
  decide +kernel
theorem c1346tr_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346tr.values = true := by
  decide +kernel
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1346tl c1346tr (by decide +kernel) c1346tl_closed c1346tr_closed
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 17389273217
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c304cfdf3f700100c3c3000040c1
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc3300f8cfef3fbc3f
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 17389433217
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f3f4002c00b0c100c3c300304cfd
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc3f33fbcfe30cc3ff
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 17390073217
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbcfdf00803e30f7c3d00c3c300304cfd
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff3f8c33f0cccff
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 17390233217
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fbc0200f8cfd00c3c300307cfd
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc3333fbcfe30cfc3f
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 17390393217
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffcfe30cfc3f00fbcfdf0080c100c3c3033f4cfe
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 17390713217
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfe30cc3ff00fbcfdf0c80c100c3c3033f4cfe
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 17390873217
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c304cfdf3f7c0100c3c3030040c1
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcc3300f8cfef3fbc3f
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 17391033217
noncomputable def c1354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfe30cc3ff00fbcfdf0c80c100c3c3033f4cfe
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1354t⟩
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  decide +kernel
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 17391193217
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0cfcfe30cfc3f00fbcfdf0c80c100c3c3033f4cfe
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 17391673217
noncomputable def c1356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfe30cc3ff00fbcfdf0c80c100c3c3033f4cfe
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1356t⟩
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  decide +kernel
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 17391833217
noncomputable def c1357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfe30cc3ff00fbcfdf0c80c100c3c3033f4cfe
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1357t⟩
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  decide +kernel
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 17391993217
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0c803ef0f8cfd00c3c300307cfd
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30cfc33f0ffcff
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 18668953217
noncomputable def c1359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30cfcfd00f80c100c3c3033f7c33
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1359t⟩
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  decide +kernel
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 21228953277
noncomputable def c1360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3303f83fe30fccfd03043c10330030f0c03f00f3003e
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1360t⟩
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  decide +kernel
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 21228953457
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03043c130f40fc00c3c300fc03fc
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3300f80fe0ff8c3f
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 21228953477
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3f403e0f07ffc0304cfd0ff0cfcf3f03f000c3c3003f0ffc
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcff30ccffefffbcfe03f8cfe0ffbc33
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 22508953277
noncomputable def c1363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1ff300c1c307ccc00c3c303330fcc
noncomputable def c1363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd3f07fc103f4cfd
noncomputable def c1363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1363tll c1363tlr
noncomputable def c1363trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ffb3fe30cc0fefff403ec0fb0fe
noncomputable def c1363trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffccff3fcfff330fc3ff
noncomputable def c1363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1363trl c1363trr
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1363t⟩
theorem c1363tll_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tll.values = true := by
  decide +kernel
theorem c1363tlr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tlr.values = true := by
  decide +kernel
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1363tll c1363tlr (by decide +kernel) c1363tll_closed c1363tlr_closed
theorem c1363trl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363trl.values = true := by
  decide +kernel
theorem c1363trr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363trr.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1363trl c1363trr (by decide +kernel) c1363trl_closed c1363trr_closed
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 22508953457
noncomputable def c1364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfd3ff00c100c3c3033f03c1
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f33fc3ff0ff8c33fff403e03f83f3
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 22508953477
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfbc3e3ff7cfd0ff7ffd03f40c10f04cfc00c3c303ff0cfd
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffc330fcfffef3f83fe30ccc3f
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 23789433217
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffcc3f0ff8c3333fc3c200f80c100c3c3033f40fe
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 23789593217
noncomputable def c1367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00f8c3303fccfd00c3c3003043c2
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1367t⟩
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  decide +kernel
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 23790073217
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3c200f8c330304cfd00c3c300c040c2
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 23790233217
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff400c10c3f43cfd3fcc0f3f0000c0f0303f0c0fff0
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc3c330fccc03ff000f80c3e030080f0203f083033
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 2) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 23790873217
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fc803e30cccfd00c3c300304ffd
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 23791033217
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffffffc3f3ff8c33f3fc3f200f80c100c3c3033f4cfe
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 23791193217
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3fe30cccff33f43f200c3c30030403e
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 23791513217
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30cc0fe0ff8c3f0fc83c133f43f000c3c30030403e
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 23791673217
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff30fc3fe30cccff00f8cfd0fc80c100c3c300f040fe
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 23791833217
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03e30cccfd00c3c3003043f2
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 25068953277
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303ec3fbcfdc304cfd00f8fccff30ccc00c3c30f3300c1
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ffc3fccffcfffff330ff3f330cc3f33fcc0ff
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 25068953457
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30cfffd00f83f333f40c1f0f4cfc00c3c303ff3cfd
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 25068953477
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbcfd00fbc3e3ff00c100c3c3033f0cfd
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f30cfc330fcccff
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 813809257
noncomputable def c1379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030f30fcc0c0cf0c033000c303030c3330
noncomputable def c1379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc07f010307001cc30f0cfc33c01
noncomputable def c1379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1379tll c1379tlr
noncomputable def c1379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0bccd000b00203370cdf307c0dfc34ccd
noncomputable def c1379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3ccf8c333ccf03e030b0c200f833e
noncomputable def c1379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1379trl c1379trr
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1379t⟩
theorem c1379tll_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tll.values = true := by
  decide +kernel
theorem c1379tlr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tlr.values = true := by
  decide +kernel
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1379tll c1379tlr (by decide +kernel) c1379tll_closed c1379tlr_closed
theorem c1379trl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379trl.values = true := by
  decide +kernel
theorem c1379trr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379trr.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1379trl c1379trr (by decide +kernel) c1379trl_closed c1379trr_closed
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 813809277
noncomputable def c1380tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c3cc3f30303033000c0c30f0c3330
noncomputable def c1380tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c307c01cc30f0cfc33f01
noncomputable def c1380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1380tll c1380tlr
noncomputable def c1380trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0bccdc00b0cdf037f0d0334ccd
noncomputable def c1380trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc333ccc33ec30803ec0fb33e
noncomputable def c1380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1380trl c1380trr
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1380t⟩
theorem c1380tll_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tll.values = true := by
  decide +kernel
theorem c1380tlr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tlr.values = true := by
  decide +kernel
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1380tll c1380tlr (by decide +kernel) c1380tll_closed c1380tlr_closed
theorem c1380trl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380trl.values = true := by
  decide +kernel
theorem c1380trr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380trr.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1380trl c1380trr (by decide +kernel) c1380trl_closed c1380trr_closed
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 813809297
noncomputable def c1381tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf033f30003300c0cc333000c0c30f0c0f30
noncomputable def c1381tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f307f0103070c13007c01cc30f0cfc30f01
noncomputable def c1381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c1381tll c1381tlr
noncomputable def c1381trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c200fbccdc00b30203370cdf034f0dfc34ccd
noncomputable def c1381trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cf3333ccc0f3c0ccc330cfb33e00cc333
noncomputable def c1381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1381trl c1381trr
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1381t⟩
theorem c1381tll_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tll.values = true := by
  decide +kernel
theorem c1381tlr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tlr.values = true := by
  decide +kernel
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c1381tll c1381tlr (by decide +kernel) c1381tll_closed c1381tlr_closed
theorem c1381trl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381trl.values = true := by
  decide +kernel
theorem c1381trr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381trr.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1381trl c1381trr (by decide +kernel) c1381trl_closed c1381trr_closed
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 813809337
noncomputable def c1382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc0f30fcc3c3000c303030c0330
noncomputable def c1382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1fc33c01fc0730c3033c0c0c30f0c
noncomputable def c1382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1382tll c1382tlr
noncomputable def c1382trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c334ccdf337f0d3307cc1f0340cd
noncomputable def c1382trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc333ccc33ec30803ec0fb33e
noncomputable def c1382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1382trl c1382trr
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1382t⟩
theorem c1382tll_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tll.values = true := by
  decide +kernel
theorem c1382tlr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tlr.values = true := by
  decide +kernel
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1382tll c1382tlr (by decide +kernel) c1382tll_closed c1382tlr_closed
theorem c1382trl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382trl.values = true := by
  decide +kernel
theorem c1382trr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382trr.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1382trl c1382trr (by decide +kernel) c1382trl_closed c1382trr_closed
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 813809357
noncomputable def c1383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030f30fcc000cf0c033000c303030c3330
noncomputable def c1383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304c01f007f01fc300010c3330c3c33001
noncomputable def c1383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1383tll c1383tlr
noncomputable def c1383trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00080cdc334ccd3037c0df30400dc037f0d
noncomputable def c1383trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf33e30ccf3300fb03e0c0b302c30833e
noncomputable def c1383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1383trl c1383trr
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1383t⟩
theorem c1383tll_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tll.values = true := by
  decide +kernel
theorem c1383tlr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tlr.values = true := by
  decide +kernel
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1383tll c1383tlr (by decide +kernel) c1383tll_closed c1383tlr_closed
theorem c1383trl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383trl.values = true := by
  decide +kernel
theorem c1383trr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383trr.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1383trl c1383trr (by decide +kernel) c1383trl_closed c1383trr_closed
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 813809377
noncomputable def c1384tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c3030f30fcc000cf0c033000c303030c3330
noncomputable def c1384tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1fc33c010c3330c3c33f01
noncomputable def c1384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1384tll c1384tlr
noncomputable def c1384trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3302c30b002300bc023337ccdfc340cdc334002
noncomputable def c1384trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff330cfb33ec0f8c3ef0f8c33
noncomputable def c1384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1384trl c1384trr
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1384t⟩
theorem c1384tll_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tll.values = true := by
  decide +kernel
theorem c1384tlr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tlr.values = true := by
  decide +kernel
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1384tll c1384tlr (by decide +kernel) c1384tll_closed c1384tlr_closed
theorem c1384trl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384trl.values = true := by
  decide +kernel
theorem c1384trr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384trr.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1384trl c1384trr (by decide +kernel) c1384trl_closed c1384trr_closed
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 813809437
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc10fcf0f0010ccf0fff000cf00f3c3cfc0f0f00cfc00f30000c0f0300c3c03ff0
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc3ff303cfbc002000f830330ff34f3cd03f3403cd0c334f0cd0cf34ffcd
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 813809457
noncomputable def c1386tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0f30fcc033000c0c30f0c3330
noncomputable def c1386tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307f010307f3c0cf333c3cf3c01
noncomputable def c1386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1386tll c1386tlr
noncomputable def c1386trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008ccdf3340cdf307c0dfc370cd
noncomputable def c1386trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc333ccc33ec30803ec0fb33e
noncomputable def c1386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1386trl c1386trr
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1386t⟩
theorem c1386tll_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tll.values = true := by
  decide +kernel
theorem c1386tlr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tlr.values = true := by
  decide +kernel
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1386tll c1386tlr (by decide +kernel) c1386tll_closed c1386tlr_closed
theorem c1386trl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386trl.values = true := by
  decide +kernel
theorem c1386trr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386trr.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1386trl c1386trr (by decide +kernel) c1386trl_closed c1386trr_closed
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 813809477
noncomputable def c1387tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3cc3f3030f033000c0c30f0c3330
noncomputable def c1387tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c13307c01ccf0f3cfcf3f01
noncomputable def c1387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1387tll c1387tlr
noncomputable def c1387trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f02c00bc02cc08ccdfc340cdc337ccd
noncomputable def c1387trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3ccf8c333ccf03e330bcc200f833e
noncomputable def c1387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1387trl c1387trr
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1387t⟩
theorem c1387tll_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tll.values = true := by
  decide +kernel
theorem c1387tlr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tlr.values = true := by
  decide +kernel
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1387tll c1387tlr (by decide +kernel) c1387tll_closed c1387tlr_closed
theorem c1387trl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387trl.values = true := by
  decide +kernel
theorem c1387trr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387trr.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1387trl c1387trr (by decide +kernel) c1387trl_closed c1387trr_closed
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 813809497
noncomputable def c1388tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3cc3f3030f033000c0c30f0c3330
noncomputable def c1388tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c13307c01ccf0f3cfcf3f01
noncomputable def c1388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1388tll c1388tlr
noncomputable def c1388trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ec00b302c308ccdfc340cdc337ccd
noncomputable def c1388trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cfc330cfb33e30ccf33
noncomputable def c1388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1388trl c1388trr
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1388t⟩
theorem c1388tll_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tll.values = true := by
  decide +kernel
theorem c1388tlr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tlr.values = true := by
  decide +kernel
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1388tll c1388tlr (by decide +kernel) c1388tll_closed c1388tlr_closed
theorem c1388trl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388trl.values = true := by
  decide +kernel
theorem c1388trr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388trr.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1388trl c1388trr (by decide +kernel) c1388trl_closed c1388trr_closed
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 813809557
noncomputable def c1389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0f30fcc033000c0c30f0c3330
noncomputable def c1389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307f010307f3c0cf333c3cf3c01
noncomputable def c1389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1389tll c1389tlr
noncomputable def c1389trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008ccdf3340cdf307c0dfc370cd
noncomputable def c1389trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc333ccc33ec30803ec0fb33e
noncomputable def c1389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1389trl c1389trr
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1389t⟩
theorem c1389tll_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tll.values = true := by
  decide +kernel
theorem c1389tlr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tlr.values = true := by
  decide +kernel
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1389tll c1389tlr (by decide +kernel) c1389tll_closed c1389tlr_closed
theorem c1389trl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389trl.values = true := by
  decide +kernel
theorem c1389trr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389trr.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1389trl c1389trr (by decide +kernel) c1389trl_closed c1389trr_closed
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 813809597
noncomputable def c1390tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4580cfb250000fb32b108b480002010000000c804000598caa4000000006008b480067900000c632a9000219f69ac
noncomputable def c1390tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ed38930116000120c00031954830001665520d69200003020012c631954004d98c6550012fb31954002000058e
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2308925005) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x67d8067beccb318c6300030000), (unpackWindows 4 3 5 0x11645a40020000), c1390t⟩
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tl.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390tr.values = true := by
  decide +kernel
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 2) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2308925005) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 813817217
noncomputable def c1391tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30013004f30fcc0001f0c033000c303030c3330
noncomputable def c1391tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034cc1f30400dfc040c10c073013c070c1
noncomputable def c1391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1391tll c1391tlr
noncomputable def c1391trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b0cd3337ccd3c37f0df03430dcc340cd
noncomputable def c1391trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf33e30ccf3300fb03ecc080c2c30833e
noncomputable def c1391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1391trl c1391trr
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1391t⟩
theorem c1391tll_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tll.values = true := by
  decide +kernel
theorem c1391tlr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tlr.values = true := by
  decide +kernel
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1391tll c1391tlr (by decide +kernel) c1391tll_closed c1391tlr_closed
theorem c1391trl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391trl.values = true := by
  decide +kernel
theorem c1391trr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391trr.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1391trl c1391trr (by decide +kernel) c1391trl_closed c1391trr_closed
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 813825217
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c002000f8f0cdfc03430cdfc337f00100307f030000c0f0303c004f00d
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cff0f33c0cff0330c3ccf33efccf8033e3c0fbf03e0ccf83033
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 2093833217
noncomputable def c1393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3070f0f007c3000c303030c00f0
noncomputable def c1393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337fc103373c13307cc10f04fc1
noncomputable def c1393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1393tll c1393tlr
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3cc0f3ccff330c3c333c3f8c33c0fbccdc00803e03fb333
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1393t⟩
theorem c1393tll_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tll.values = true := by
  decide +kernel
theorem c1393tlr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tlr.values = true := by
  decide +kernel
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1393tll c1393tlr (by decide +kernel) c1393tll_closed c1393tlr_closed
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 8493833217
noncomputable def c1394tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72e20000805cbbb6926b822d200008040003692690000000006008b4800669072e20019a408bbb6926b8
noncomputable def c1394tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11749369748bbd24d75172ef4935d448bb80cd7510001493480404580cda25bb960336915cbb80cd751
noncomputable def c1394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1394tll c1394tlr
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbb9726d2f2eee599b4bcb011726d2f2d77749b492f5ddc66d24bc00249b492f011666d2f2eee5800089b5ddcda496d804580004835ddc00196d969200003025c480000c08002000058e0008da496d800219b492f
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3222788168285) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x126d0cda3692a49a03340030000), (unpackWindows 9 3 5 0x397722eee5c57775dcb011645a40020000), c1394t⟩
theorem c1394tll_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394tll.values = true := by
  decide +kernel
theorem c1394tlr_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394tlr.values = true := by
  decide +kernel
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1394tll c1394tlr (by decide +kernel) c1394tll_closed c1394tlr_closed
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 2) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3222788168285) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 11053833217
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x45b60db4d22e666db14400000032010001470c80404580cdb2522e666c1b808b9c1b06e0000000006000005a8e18022d20019a408b48000201
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x116db526ec0458000483000866da8bc00241b6a2f0000db51c4973c00cd85a5a480000c08002000058e00096a3963973c360d85a
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599619497041) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x20db19b66da906c0cd85a8e6c1a03340030000), (unpackWindows 5 3 5 0x1173011645a40020000), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599619497041) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 14893833217
noncomputable def c1396tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x116033f49634c80179f022d200008040000003201a2da0002e6004c80cf9e8000000006028b6800018022d20019e4234c80039f0
noncomputable def c1396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4620bce9c41188073a718c6201ce9c400899f3a71000867cf99411a02f3e658d16005f8d411a0073e658c6801cf99631a02f3e65
noncomputable def c1396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2423837965877) c1396tll c1396tlr
noncomputable def c1396trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x46801f32be345800068f0000f9f224c00219facaf0468033d73a31a00175ce5a480000c08002000058e8c68000d7380458000483
noncomputable def c1396trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d160001b7c008de7c8d3046379f234e318de7c8d3002239f234c1188e7c8d304680bf32be31a02fccaf8d160019afe3188e7c8d3
noncomputable def c1396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412161518767) c1396trl c1396trr
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411761449585) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2e0bcccf98073019e00180018000), (unpackWindows 10 3 5 0x231a02348c6208c4008c68b011645a40020000), c1396t⟩
theorem c1396tll_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tll.values = true := by
  decide +kernel
theorem c1396tlr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tlr.values = true := by
  decide +kernel
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2423837965877) c1396tll c1396tlr (by decide +kernel) c1396tll_closed c1396tlr_closed
theorem c1396trl_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396trl.values = true := by
  decide +kernel
theorem c1396trr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396trr.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412161518767) c1396trl c1396trr (by decide +kernel) c1396trl_closed c1396trr_closed
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411761449585) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 23853833217
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8000163804580cdb2522e266db555692000030222d200008040000003201000000006000005aae18022d20019a4000055c3201
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x49b6daef70116db562ec045b6dacc70126db6bb9c04580004830000db55c480025b599ae00096d7673800219b6aaf
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 631956878) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xdb68cdb36d5b55c03340030000), (unpackWindows 4 3 5 0x11645a40020000), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 631956878) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 813889237
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0cc00c10c3f7c0020033003cc000c0f03000030f001
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 813889437
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0f0fcfc3f003fc3c0f3f03c000c0f030fc0c030fc
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033fc3f7c002000f830fdfcff0f00100304f0fd
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 813889457
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330c3f7c002000f8f001000c0f03000ff000c1
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 813889597
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303303fcfc0020cff43ffd000f8f0010030403fc000c0f03003ff030fd
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 2) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 17453897217
noncomputable def c1402tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d1999b9bad9c6666e6eb400037377110116033729400219b9bad22d200008066ba8000201000000006008b480066909aea0019a400000003201
noncomputable def c1402tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ce37ddf7340e8b737dcd8ce2dcdf7340e8df77dcd001dbbeef15d19eefbbc5001d9beef15d19e6fbbc59c679beef16719eefbbc5
noncomputable def c1402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100103993) c1402tll c1402tlr
noncomputable def c1402trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d19e6fb8de9c679bee379d1999b98de9c6666e637800766fb8de746600196da71980065b65a480000c0975200003020008000163800719b98de
noncomputable def c1402trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ce37dde7bc0e8b7379ef8ce2dcde7bc0e8df779ef8cd60002a6c0e880cd9e77467bbee37a719eefb8de0116000120e33880cd9e7
noncomputable def c1402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1995421918) c1402trl c1402trr
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2419543825621) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xddf79beccdcdf776e6e03340030000), (unpackWindows 11 3 5 0x135d6719ba338ce20744007466b011645a40020000), c1402t⟩
theorem c1402tll_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tll.values = true := by
  decide +kernel
theorem c1402tlr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tlr.values = true := by
  decide +kernel
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100103993) c1402tll c1402tlr (by decide +kernel) c1402tll_closed c1402tlr_closed
theorem c1402trl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trl.values = true := by
  decide +kernel
theorem c1402trr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trr.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1995421918) c1402trl c1402trr (by decide +kernel) c1402trl_closed c1402trr_closed
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2419543825621) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 4653905217
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330cfcc0cc30cf30ff8c03e00ff83033f000830fdcc3f4f001000c0f03000304003e
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 2) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 5933905217
noncomputable def c1404tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x42df3dd8a15010b7e16628541431f8598a1500046cf7628541431700018f100000000000c0000008594030010b2400063c40011b8598a150
noncomputable def c1404tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x10b5d98a14d95b50c0063dd5d7d430018f757400006500c40110b24000010054317000004010000000031004010b0063dd25
noncomputable def c1404tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355276437365072) c1404tlll c1404tllr
noncomputable def c1404tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x7d43198a165f4010b6628597d6d43198a165f400047628596d10b5dd8a14d954317762853650001198a165b543170063d375
noncomputable def c1404tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1228596cb8000485940b0e0000228594048c5c4000006026d431d8a165f5f50c7628597d2c91000001808000400000b0e
noncomputable def c1404tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1148738623869) c1404tlrl c1404tlrr
noncomputable def c1404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355242753938277) c1404tll c1404tlr
noncomputable def c1404trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x7d43063d37d78c7d418f762326d43063d37d7846d418f7623211b52285988c8b7d48a16623231f52285988c8b7d418f76232
noncomputable def c1404trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x42e28595d0c46d400018c3f31f50000630fdb50c0000171b6d43228537d79f50c8a14df5e0042c0000240df50c0000171b
noncomputable def c1404trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1149072891742) c1404trll c1404trlr
noncomputable def c1404trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x11b521662321c011b762854670046c018f51dd431f7628544f10b7d98a1513d431f6628544f10b7dd8a1513c011b66285467
noncomputable def c1404trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x7d43063dd5e2df50c8a16578b6d43063dd5e2cc7d43dd88c8731f521662321c46d43dd88c872df50f762321db50c8a16578b
noncomputable def c1404trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 202123402316935) c1404trrl c1404trrr
noncomputable def c1404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 355275406300239) c1404trl c1404trr
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17598733102) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x3dd8a16627628598a118f76285985940018f000180000), (unpackWindows 13 3 6 0x1431f10b7c011b50c5cc7d42df5046d47d431b50c0042c42c9000100000), c1404t⟩
theorem c1404tlll_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tlll.values = true := by
  decide +kernel
theorem c1404tllr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tllr.values = true := by
  decide +kernel
theorem c1404tll_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355276437365072) c1404tlll c1404tllr (by decide +kernel) c1404tlll_closed c1404tllr_closed
theorem c1404tlrl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tlrl.values = true := by
  decide +kernel
theorem c1404tlrr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tlrr.values = true := by
  decide +kernel
theorem c1404tlr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1148738623869) c1404tlrl c1404tlrr (by decide +kernel) c1404tlrl_closed c1404tlrr_closed
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355242753938277) c1404tll c1404tlr (by decide +kernel) c1404tll_closed c1404tlr_closed
theorem c1404trll_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trll.values = true := by
  decide +kernel
theorem c1404trlr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trlr.values = true := by
  decide +kernel
theorem c1404trl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1149072891742) c1404trll c1404trlr (by decide +kernel) c1404trll_closed c1404trlr_closed
theorem c1404trrl_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trrl.values = true := by
  decide +kernel
theorem c1404trrr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trrr.values = true := by
  decide +kernel
theorem c1404trr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 202123402316935) c1404trrl c1404trrr (by decide +kernel) c1404trrl_closed c1404trrr_closed
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 355275406300239) c1404trl c1404trr (by decide +kernel) c1404trl_closed c1404trr_closed
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 2) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17598733102) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 9773905217
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x80001638045ca52bf55a480000c080024a52be522eb294a37400219b2be50116d94afd48ba99b28dd0001770c80404580cdda522d20000804000000018000012bb86008b480066900000000c8048bab6528dd
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4c80cd96f0132d94a57c04cca5295f22fad94a51c045ca57abb22fa66ca51c8beca529470116000120c045b651ed601172947b580024a57cae0000d95dc480004a57712000866ef2b8045b657abb
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 615441806) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4a576caf2949b2919b295dc03340030000), (unpackWindows 4 3 5 0x11645a40020000), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 2) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 615441806) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 11053905217
noncomputable def c1406tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd00304f03dfc0f4f001000c0f030fc0c3f001
noncomputable def c1406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33efc0f8033e0ccf8303efc3f7c002000f8f03e
noncomputable def c1406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1406tll c1406tlr
noncomputable def c1406trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0333cffbf3fe0c0cc03fe0c3f8f0fefc3f833fe
noncomputable def c1406trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33c30cf3c33cf00f0c3ccf0f3fc3cff00f
noncomputable def c1406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1406trl c1406trr
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1406t⟩
theorem c1406tll_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tll.values = true := by
  decide +kernel
theorem c1406tlr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tlr.values = true := by
  decide +kernel
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1406tll c1406tlr (by decide +kernel) c1406tll_closed c1406tlr_closed
theorem c1406trl_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trl.values = true := by
  decide +kernel
theorem c1406trr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406trr.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1406trl c1406trr (by decide +kernel) c1406trl_closed c1406trr_closed
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 2) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 12333905217
noncomputable def c1407tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x6c60c4010003cd4a035e042c9000004010000000031004000f18d80d780000000000c00000035b1830010b2400063440000f80d80d78
noncomputable def c1407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x80d6c60210b54d80d45b442d54a03516d2c91000001808000f80d49e6100000d80d6cf400004a035b3d0003c63527984000f35261e61
noncomputable def c1407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1146762779429) c1407tll c1407tlr
noncomputable def c1407trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x10b000009030042e0351755803de18d4a06200f7a0352818803de3603604a00010d6c62c38000418d6d72e00f78018d812803de4a03604a
noncomputable def c1407trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x42e035261dc000418d4985f0045c018d49bc42dd360352470000126183c4c010b80d6d51b00010d49860bc42dd4a035247
noncomputable def c1407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 891686675) c1407trl c1407trr
noncomputable def c1407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17179872014) c1407tl c1407tr
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0xd4a080d80636080d6cd49880d4863524a034d80d00634d6c6000180000), (unpackWindows 5 3 6 0xf0042c42c9000100000), c1407t⟩
theorem c1407tll_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tll.values = true := by
  decide +kernel
theorem c1407tlr_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tlr.values = true := by
  decide +kernel
theorem c1407tl_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1146762779429) c1407tll c1407tlr (by decide +kernel) c1407tll_closed c1407tlr_closed
theorem c1407trl_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407trl.values = true := by
  decide +kernel
theorem c1407trr_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407trr.values = true := by
  decide +kernel
theorem c1407tr_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 891686675) c1407trl c1407trr (by decide +kernel) c1407trl_closed c1407trr_closed
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17179872014) c1407tl c1407tr (by decide +kernel) c1407tl_closed c1407tr_closed
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 16173905217
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c002000f8f0fdfc0f430fdfc3f7f00100307f030000c0f0303c004f03d
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ff3c0fff03f0c3fcf3fefcff803fe3c3fbf0fe0cff83033
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 2) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 17453905217
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c002000f830fd3c3f7f0fd3c007f001000c0f030fc0c000c1
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff0330c3fcf0ff3cffbf3fefc0f803fe0cff83033
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 2) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 18733905217
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c002000f830fd3c3f7f0fd3c007f001000c0f030fc0c000c1
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fff03f0c3fcf0ff0c0cff0330cff8f3fefcff8f03f
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 2) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 22573905217
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0020fff4fffd3cff403fd0cff40ffd0c3f400c1033040f30000c0f0303c004f0fd
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3cffc3fff3c3fc3ff30c3fc33ff0c0cc0ffe0fff803fe000f80f3e0cff833f3
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 2) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 23853905217
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc003e00ff830330030430fd000c0f0303c007c002
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 2) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 25133905217
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3e0cff43ffdf000800c1000c0f0303c00430fd
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc33ff03ffc30ff03ff8303303fcc03ff
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 23853913217
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff430fd3c3f4f3fd3c00400c1000c0f03003cc00cc1
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc3ff300ffc33ff03ff8303303f08003e03cf833f3
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 814609257
noncomputable def c1415tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0333c0c0c03333303ccc3300cf0cc3033030cc33030000c0303000cc03330
noncomputable def c1415tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33307ccc10330700c1303070cc130c04c0013c007c30cc0c30c30c0cc3000c1
noncomputable def c1415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c1415tll c1415tlr
noncomputable def c1415trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3373ccd333340ccdc3337cccd3033400cdc0334f00dcf304fcc13cc37c0cd
noncomputable def c1415trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cf3cf30c3cfc33e0c0cf30f3c0cfb003e00cfb0cf2f00cb00f2000f8c33e
noncomputable def c1415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1415trl c1415trr
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c1415t⟩
theorem c1415tll_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tll.values = true := by
  decide +kernel
theorem c1415tlr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tlr.values = true := by
  decide +kernel
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c1415tll c1415tlr (by decide +kernel) c1415tll_closed c1415tlr_closed
theorem c1415trl_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415trl.values = true := by
  decide +kernel
theorem c1415trr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415trr.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1415trl c1415trr (by decide +kernel) c1415trl_closed c1415trr_closed
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
