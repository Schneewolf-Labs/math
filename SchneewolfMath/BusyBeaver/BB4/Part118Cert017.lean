import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1444M : Machine 4 := unpackMachine4 9513033217
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0f0343f0d00f043f0100304300d0c0043ff00000430f0000c000f00f3c03c01
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f033f80c3e003f80f0333fc8cf3230fc80c32000c8c032330c8003e
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 2) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 10793033217
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f033f80c3e003f80f0333fc8cf3230fc80c32000c8c032330c8003e
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 2) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 12073033217
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0fc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f0000c00fe033f80f03000f8c3f233fc8cc32300c80c3233cc80c3e
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 2) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 14633033217
noncomputable def c1447tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc030f00f3c033f00ccc03f30000c030300f0c000f0
noncomputable def c1447tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0d0c0343c0d0cc3400c10f00433010fc0403c1
noncomputable def c1447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c1447tll c1447tlr
noncomputable def c1447trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c8c33233cc8c0f2300c80c320333403cd03f34cc32
noncomputable def c1447trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f00c0c0f03000fc00fe33fc8003e030f80cfe
noncomputable def c1447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1447trl c1447trr
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1447t⟩
theorem c1447tll_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tll.values = true := by
  decide +kernel
theorem c1447tlr_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tlr.values = true := by
  decide +kernel
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c1447tll c1447tlr (by decide +kernel) c1447tll_closed c1447tlr_closed
theorem c1447trl_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447trl.values = true := by
  decide +kernel
theorem c1447trr_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447trr.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1447trl c1447trr (by decide +kernel) c1447trl_closed c1447trr_closed
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 2) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 15913033217
noncomputable def c1448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cfe030f800fe03c0cc3f233fc8cc32300c80c3233cc8003e
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1448t⟩
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448tl.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448tr.values = true := by
  decide +kernel
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 2) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 18473033217
noncomputable def c1449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd0fc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f0fc0c003f0f00c0cfe0c00c0f03030f8cff2000f8cf32030c8cc3230fc800fe
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1449t⟩
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tl.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 21033033217
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cfe030f800fe03c0cc3f233fc8cc32300c80c3233cc8003e
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 22313033217
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3403cd0c03400c100f043c0d0f0043ff00c00430f0000c000f00f3c03f01
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cfe030f800fe03c0cc3f233fc8cc32300c80c3233cc8003e
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 23593033217
noncomputable def c1452tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33010fc043ff00c0043c010f3c003f0000c000f00c3c033f0
noncomputable def c1452tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd03f3430cd0f33403cd0f034330d00f040fc10c0343f0d
noncomputable def c1452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1452tll c1452tlr
noncomputable def c1452trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f233fc8c0f2033c8ccf230cc8cf32300c80c32330c800f2
noncomputable def c1452trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc003f030fc033f00ff80ffe030f800fe033f80f03
noncomputable def c1452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1452trl c1452trr
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1452t⟩
theorem c1452tll_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tll.values = true := by
  decide +kernel
theorem c1452tlr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tlr.values = true := by
  decide +kernel
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1452tll c1452tlr (by decide +kernel) c1452tll_closed c1452tlr_closed
theorem c1452trl_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452trl.values = true := by
  decide +kernel
theorem c1452trr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452trr.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1452trl c1452trr (by decide +kernel) c1452trl_closed c1452trr_closed
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 2) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 24873033217
noncomputable def c1453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c010cfc03ff00c0040cf0000c000f00c3c03cf0
noncomputable def c1453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34330d0fc34300d0fc0400c100f043c0d
noncomputable def c1453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c1453tll c1453tlr
noncomputable def c1453trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f233cc8c0f2333c80332300c80c32330c8c332
noncomputable def c1453trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc00c3000fc0cfe000f80c3e003f80f03
noncomputable def c1453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1453trl c1453trr
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1453t⟩
theorem c1453tll_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tll.values = true := by
  decide +kernel
theorem c1453tlr_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tlr.values = true := by
  decide +kernel
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c1453tll c1453tlr (by decide +kernel) c1453tll_closed c1453tlr_closed
theorem c1453trl_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453trl.values = true := by
  decide +kernel
theorem c1453trr_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453trr.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1453trl c1453trr (by decide +kernel) c1453trl_closed c1453trr_closed
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 617033217
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f343f010030403cd0ffc03001000c030f00f3c03c01
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03030f800030300ccff2330c8cf3230fc8003e
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 745033217
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f3703200f8c0100c0cf03fc00c1
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 8489033217
noncomputable def c1456tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32010001ae0c805305e1b36f84c16004dbe0045e1b36f80116000080409782986c0001eda61b00045800769000000000600000375c180001e0a61b00097b6986c0
noncomputable def c1456tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x25e09b6164007b66d8597c174c3693400780ed859001e09b6164000530dd3d00134c374f4002366db2d000803b6cb4098026db2d0260d9b6cb5f058000a4d
noncomputable def c1456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2131780176413) c1456tll c1456tlr
noncomputable def c1456trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12f861b35b602600a616d92f800135b603e0001d6d80f800135b603e186cd6d88b2000038200080001638004d30d8694c160053d85305e1b4f61011786ebdc4002375c58e
noncomputable def c1456trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4be186d30bc004cdb67c303e000530bd2f80014c2f03e186d30bc0001db6793000136d9e4c8bf530d9ea82fc000274a0bf530d9d2000186e920c00061bae27
noncomputable def c1456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40859436470) c1456trl c1456trr
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40725043289) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1bae61ba6d300a630da0014c366004e986b66d04da03b40038000), (unpackWindows 10 3 5 0x12f801f0026004bc007a60b011600240020000), c1456t⟩
theorem c1456tll_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tll.values = true := by
  decide +kernel
theorem c1456tlr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tlr.values = true := by
  decide +kernel
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2131780176413) c1456tll c1456tlr (by decide +kernel) c1456tll_closed c1456tlr_closed
theorem c1456trl_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trl.values = true := by
  decide +kernel
theorem c1456trr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456trr.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40859436470) c1456trl c1456trr (by decide +kernel) c1456trl_closed c1456trr_closed
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 2) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40725043289) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 21289033217
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccc03f300c8003e303f833c1cc0343001000c030f00030403cd
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 2) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 873033237
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e0ccccf20f370323fc83cc300400c00c0cf003300c1
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 873033257
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8333c0c8cf23fc80c103343cc00c0cf030043cd
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 873033397
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0ccf03233c8ff230040c100c0cf00f303cd
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 11177033217
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8003efc30403cdf0f3730010030730f0000c030f00c004f0c1
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33fff330cfcff3f3fccf80f330ccfb333e3ccf8ff33
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 23977033217
noncomputable def c1462tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc10cc343f010f00433010030433f00ffc03cf0000c030f000fc03001
noncomputable def c1462tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8cc3203f343fcd3ff3403cd0cf343ccd0c334f0cd3f334f3cd
noncomputable def c1462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1462tll c1462tlr
noncomputable def c1462trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fe03ff80cfe000f80c3e00ff8ccf230fc8c0f233cc800f2033c8cff2
noncomputable def c1462trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff0fcfcf0ff3f3fc033f0ccfc3ff303ccc33f3030fc0f3f
noncomputable def c1462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c1462trl c1462trr
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1462t⟩
theorem c1462tll_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tll.values = true := by
  decide +kernel
theorem c1462tlr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tlr.values = true := by
  decide +kernel
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1462tll c1462tlr (by decide +kernel) c1462tll_closed c1462tlr_closed
theorem c1462trl_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462trl.values = true := by
  decide +kernel
theorem c1462trr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462trr.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c1462trl c1462trr (by decide +kernel) c1462trl_closed c1462trr_closed
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 2345033217
noncomputable def c1463tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3001003070cf0333c03cf0c3cc030f0000c3003003cc00cf0
noncomputable def c1463tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d0fc34c3c10cf04300d3330403c1303040cc1c330703c1
noncomputable def c1463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1463tll c1463tlr
noncomputable def c1463trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe033fb0f3e003fb00fe000fb003e00f3703cd300c80f3e
noncomputable def c1463trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3303cc00f0303f0c0f33ccc000f333f80f33c3ccf000f
noncomputable def c1463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199934) c1463trl c1463trr
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c1463t⟩
theorem c1463tll_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tll.values = true := by
  decide +kernel
theorem c1463tlr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tlr.values = true := by
  decide +kernel
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1463tll c1463tlr (by decide +kernel) c1463tll_closed c1463tlr_closed
theorem c1463trl_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463trl.values = true := by
  decide +kernel
theorem c1463trr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463trr.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199934) c1463trl c1463trr (by decide +kernel) c1463trl_closed c1463trr_closed
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 3625033217
noncomputable def c1464tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c33c0ccf00f3c030f0000c000f0c03c00cf0
noncomputable def c1464tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330400c1c03040f010000700010c0070f01
noncomputable def c1464tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c1464tlll c1464tllr
noncomputable def c1464tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300dc3f04cfc10ff0433c100f0703c130f040fc1
noncomputable def c1464tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f373ccd00f3730cd0fc373f0d0c3343ccd
noncomputable def c1464tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c1464tlrl c1464tlrr
noncomputable def c1464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199873) c1464tll c1464tlr
noncomputable def c1464trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3e00fc80ff2000f80032ccf343fcdcff34c032
noncomputable def c1464trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff803fec0ffb0cfec03f8c0fe033f8ccfe
noncomputable def c1464trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1464trll c1464trlr
noncomputable def c1464trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003c000fc003f0f33c3ff8cffe03ccccf33
noncomputable def c1464trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3c0f0fc3c3f030fc303ccc0f00c3cc30f
noncomputable def c1464trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3087) c1464trrl c1464trrr
noncomputable def c1464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c1464trl c1464trr
noncomputable def c1464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1464tl c1464tr
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xccc00), c1464t⟩
theorem c1464tlll_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tlll.values = true := by
  decide +kernel
theorem c1464tllr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tllr.values = true := by
  decide +kernel
theorem c1464tll_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c1464tlll c1464tllr (by decide +kernel) c1464tlll_closed c1464tllr_closed
theorem c1464tlrl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tlrl.values = true := by
  decide +kernel
theorem c1464tlrr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tlrr.values = true := by
  decide +kernel
theorem c1464tlr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c1464tlrl c1464tlrr (by decide +kernel) c1464tlrl_closed c1464tlrr_closed
theorem c1464tl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199873) c1464tll c1464tlr (by decide +kernel) c1464tll_closed c1464tlr_closed
theorem c1464trll_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trll.values = true := by
  decide +kernel
theorem c1464trlr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trlr.values = true := by
  decide +kernel
theorem c1464trl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1464trll c1464trlr (by decide +kernel) c1464trll_closed c1464trlr_closed
theorem c1464trrl_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trrl.values = true := by
  decide +kernel
theorem c1464trrr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trrr.values = true := by
  decide +kernel
theorem c1464trr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3087) c1464trrl c1464trrr (by decide +kernel) c1464trrl_closed c1464trrr_closed
theorem c1464tr_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c1464trl c1464trr (by decide +kernel) c1464trl_closed c1464trr_closed
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 2) c1464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1464tl c1464tr (by decide +kernel) c1464tl_closed c1464tr_closed
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 4905033217
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0d0030403c10c0340cf0000c000f00c3c03001
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f033f80f330003c003e000c8c03203cc800fe
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 6185033217
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0d0030403c10c0340cf0000c000f00c3c03001
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c0f330003c0cfe300c8003e003f80033
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 8745033217
noncomputable def c1467tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0d0fc3403c10fc0400c10c0343ff00c0040cf0000c030f00f3c03c01
noncomputable def c1467tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0303c0cfe030f800fe03cccc3f233fc8cc3203f34c03233cc8003e
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1467t⟩
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tl.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tr.values = true := by
  decide +kernel
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 10025033217
noncomputable def c1468tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0d0c0343c0d003043c010fc0403c1000043cf00ffc030f0000c000f0033c03001
noncomputable def c1468tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03ccc000f003f8003e030f80cfe30fc8cc3233cc8c03203f340032030c8cff2
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1468t⟩
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tl.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468tr.values = true := by
  decide +kernel
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 2) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 11305033217
noncomputable def c1469tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0343f0d00f043f0100304300d0c0043cf00ffc030f0000c000f0033c03c01
noncomputable def c1469tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f033f80c3e003f80f3333fc8cf3230fc8c03203f340032330c8003e
noncomputable def c1469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1469tl c1469tr
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1469t⟩
theorem c1469tl_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tl.values = true := by
  decide +kernel
theorem c1469tr_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469tr.values = true := by
  decide +kernel
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1469tl c1469tr (by decide +kernel) c1469tl_closed c1469tr_closed
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 12585033217
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0343f0d00f043f0100304300d0c0043cf00ffc030f0000c000f0033c03c01
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c0f000cc00fe033f80f33000f8c3f233fc8cc3203f34c03233cc80c3e
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 15145033217
noncomputable def c1471tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300d0cc3430010030403c10fcc030f0000c030300ccc00cf0
noncomputable def c1471tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fc0cfe00ccc0f33300c8003e003340ccd00f3400fe
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c1471t⟩
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tl.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tr.values = true := by
  decide +kernel
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 16425033217
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3400c100f04300d0ffc03001000c030f0033c03f01
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc0cfe03ccc003f33fc8003e03f34c03230fc800fe
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 2) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 21545033217
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0343f0d00f043f0100304300d0c0043cf00ffc030f0000c000f0033c03c01
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cfe030f800fe03cccc3f233fc8cc3203f34c03233cc8003e
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 22825033217
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0d0fc3403c10fc0400c10c0343ff00c0040cf0000c030f00f3c03c01
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f030fc0cfe030f800fe03cccc3f233fc8cc3203f34c03233cc8003e
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 24105033217
noncomputable def c1475tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33010fc043ff00c0043c010f3c003f0000c030f0033c033f0
noncomputable def c1475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3430cd0f33403cd0f034330d00f040fc10c0343f0d
noncomputable def c1475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1475tll c1475tlr
noncomputable def c1475trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f233fc8c0f2033c8ccf230cc8cf320ff34c032330c800f2
noncomputable def c1475trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc003f030fc033f00ff80ffe030f800fe033f80f33
noncomputable def c1475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1475trl c1475trr
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1475t⟩
theorem c1475tll_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tll.values = true := by
  decide +kernel
theorem c1475tlr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tlr.values = true := by
  decide +kernel
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1475tll c1475tlr (by decide +kernel) c1475tll_closed c1475tlr_closed
theorem c1475trl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475trl.values = true := by
  decide +kernel
theorem c1475trr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475trr.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1475trl c1475trr (by decide +kernel) c1475trl_closed c1475trr_closed
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 25385033217
noncomputable def c1476tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33010fc043ff00c0043c010f3c003f0000c030f0033c033f0
noncomputable def c1476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3430cd0f33403cd0f034330d00f040fc10c0343f0d
noncomputable def c1476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1476tll c1476tlr
noncomputable def c1476trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e030f8ccf230fc8cff230cc8cf320ff34c032330c8c0f2
noncomputable def c1476trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc003f030fc033f03ccc00f3033f803fe03ff80cf3
noncomputable def c1476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1476trl c1476trr
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1476t⟩
theorem c1476tll_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tll.values = true := by
  decide +kernel
theorem c1476tlr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tlr.values = true := by
  decide +kernel
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1476tll c1476tlr (by decide +kernel) c1476tll_closed c1476tlr_closed
theorem c1476trl_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476trl.values = true := by
  decide +kernel
theorem c1476trr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476trr.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1476trl c1476trr (by decide +kernel) c1476trl_closed c1476trr_closed
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 8809033217
noncomputable def c1477tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c13004f010304cf000c303030c0ff0
noncomputable def c1477tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf34ccd0f340cd3f04c0d3c370cd
noncomputable def c1477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1477tll c1477tlr
noncomputable def c1477trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfb03e0cfb3f2c0cb332c3c803e
noncomputable def c1477trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3cf33cff8333cccc00f
noncomputable def c1477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1477trl c1477trr
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1477t⟩
theorem c1477tll_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tll.values = true := by
  decide +kernel
theorem c1477tlr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tlr.values = true := by
  decide +kernel
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1477tll c1477tlr (by decide +kernel) c1477tll_closed c1477tlr_closed
theorem c1477trl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477trl.values = true := by
  decide +kernel
theorem c1477trr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477trr.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1477trl c1477trr (by decide +kernel) c1477trl_closed c1477trr_closed
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 21609033217
noncomputable def c1478tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0103070c133c0ff000c00f0c3c0c01
noncomputable def c1478tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc334ccd0f34f0dcf04fc130340cd
noncomputable def c1478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1478tll c1478tlr
noncomputable def c1478trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfec0f833eccfb3f2c0cb332c3c803e
noncomputable def c1478trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3330ffb3fe0cccf33
noncomputable def c1478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1478trl c1478trr
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1478t⟩
theorem c1478tll_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tll.values = true := by
  decide +kernel
theorem c1478tlr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tlr.values = true := by
  decide +kernel
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1478tll c1478tlr (by decide +kernel) c1478tll_closed c1478tlr_closed
theorem c1478trl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478trl.values = true := by
  decide +kernel
theorem c1478trr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478trr.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1478trl c1478trr (by decide +kernel) c1478trl_closed c1478trr_closed
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 3753033217
noncomputable def c1479tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb92000207404480002010000000c80400034e3201bba8001d6e1d8a00075b80000000060000049a71800112001d64318a00075b8
noncomputable def c1479tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d7700ebc51c6280001d0404a2e4d741a3ae03add26eea0000741c6120002074044ae4d81d000803ae495d8a0000741
noncomputable def c1479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2028432525341) c1479tll c1479tlr
noncomputable def c1479trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d7700074ae0000b934e08002000048e0009269d239d470000382763003af14718c00ebc5122480000e0b1470000382
noncomputable def c1479trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x249b0a27bbb0004289dd8c0010a27c630004289c0001d726937630001d2bb18c00074ae251c75caed9d770010a27
noncomputable def c1479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3224446727342) c1479trl c1479trr
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3224447663185) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xeb92e4d01d7269c0038000), (unpackWindows 13 3 5 0x6318763177628ebe3147629775004a3aee251c02240020000), c1479t⟩
theorem c1479tll_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tll.values = true := by
  decide +kernel
theorem c1479tlr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tlr.values = true := by
  decide +kernel
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2028432525341) c1479tll c1479tlr (by decide +kernel) c1479tll_closed c1479tlr_closed
theorem c1479trl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trl.values = true := by
  decide +kernel
theorem c1479trr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479trr.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3224446727342) c1479trl c1479trr (by decide +kernel) c1479trl_closed c1479trr_closed
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3224447663185) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 5033033217
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c03fe03ccc0cf2300c800f2000f83ccd03f0430cd0c00400300c3c003f00030403cd
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 2) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 6313033217
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcd300c803cd0c3343ccd0cf3430010030403f0000c030f003fc00fc1
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f033cc03f303fcc0ffe03ccc003e00fc80ff200ff800f3
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 2) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 8873033217
noncomputable def c1482tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00433f00ffc03cf0000c00c300c3c003f0
noncomputable def c1482tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf343ccd00f340fc10cc043f010030430cd
noncomputable def c1482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c1482tll c1482tlr
noncomputable def c1482trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c8c0f2033c8c3320ff34c032330c8cf32
noncomputable def c1482trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c0f3300c3c03fe33fc8003e030f80ffe
noncomputable def c1482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1482trl c1482trr
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1482t⟩
theorem c1482tll_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tll.values = true := by
  decide +kernel
theorem c1482tlr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tlr.values = true := by
  decide +kernel
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c1482tll c1482tlr (by decide +kernel) c1482tll_closed c1482tlr_closed
theorem c1482trl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482trl.values = true := by
  decide +kernel
theorem c1482trr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482trr.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1482trl c1482trr (by decide +kernel) c1482trl_closed c1482trr_closed
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 10153033217
noncomputable def c1483tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30043c010ffc000010c0043cf000fc030f0000c000f0033c033f0
noncomputable def c1483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3433cd0fc3430cd0f334300d0f03403c10fc0400c103f04330d
noncomputable def c1483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c1483tll c1483tlr
noncomputable def c1483trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c8ccf203cc8cf32303c8cc3200cc8c0320ff340032030c8c332
noncomputable def c1483trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f03ccc000f0303c0cfe00ff80c3e33fc8003e003f80ffe
noncomputable def c1483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1483trl c1483trr
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1483t⟩
theorem c1483tll_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tll.values = true := by
  decide +kernel
theorem c1483tlr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tlr.values = true := by
  decide +kernel
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c1483tll c1483tlr (by decide +kernel) c1483tll_closed c1483tlr_closed
theorem c1483trl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trl.values = true := by
  decide +kernel
theorem c1483trr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trr.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1483trl c1483trr (by decide +kernel) c1483trl_closed c1483trr_closed
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 11433033217
noncomputable def c1484tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33010fc043ff00c0043c010f3c003f0000c000f00c3c033f0
noncomputable def c1484tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd03f3430cd0f33403cd0f034330d00f040fc10c0343f0d
noncomputable def c1484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1484tll c1484tlr
noncomputable def c1484trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f233fc8c0f2033c8ccf2330c8c332000c8c032030c8cf32
noncomputable def c1484trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c000f0303c030f00ff80ffe030f800fe033f80f33
noncomputable def c1484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1484trl c1484trr
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1484t⟩
theorem c1484tll_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tll.values = true := by
  decide +kernel
theorem c1484tlr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tlr.values = true := by
  decide +kernel
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1484tll c1484tlr (by decide +kernel) c1484tll_closed c1484tlr_closed
theorem c1484trl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484trl.values = true := by
  decide +kernel
theorem c1484trr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484trr.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1484trl c1484trr (by decide +kernel) c1484trl_closed c1484trr_closed
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 12713033217
noncomputable def c1485tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33010ffc030010f00403f0000c030f00f3c033f0
noncomputable def c1485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3433cd03f343ccd003040fc10c33403cd
noncomputable def c1485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1485tll c1485tlr
noncomputable def c1485trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc80cf2333c800f2330c8c33233cc8c0f2
noncomputable def c1485trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c0f3300c3c0ffe000f80c3e00ff80c33
noncomputable def c1485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1485trl c1485trr
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1485t⟩
theorem c1485tll_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tll.values = true := by
  decide +kernel
theorem c1485tlr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tlr.values = true := by
  decide +kernel
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1485tll c1485tlr (by decide +kernel) c1485tll_closed c1485tlr_closed
theorem c1485trl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trl.values = true := by
  decide +kernel
theorem c1485trr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trr.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1485trl c1485trr (by decide +kernel) c1485trl_closed c1485trr_closed
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 15273033217
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc03fe03ccc0cf200f34c032000f830cd003040fc100fc000300c3c03cf00c0043ccd
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 16553033217
noncomputable def c1487tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3043cc1003043f01cfc0430c10c0043ff0cffc330f0000c030f000fc33001
noncomputable def c1487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf34c3cd0f33430cdcc3373ccd0fc373fc1cc0340fc10cf0733c10ff073f0d
noncomputable def c1487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c1487tll c1487tlr
noncomputable def c1487trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f80cfe300f8cff2000f8cf3e033cb3fcd300c8cfcdccf340fcd0ff34c3f2
noncomputable def c1487trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfccf3f00cfc0c3f330fcc33fcfccc0f330fccc0ffe00ff8c3fe33ff8c03f
noncomputable def c1487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c1487trl c1487trr
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c1487t⟩
theorem c1487tll_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tll.values = true := by
  decide +kernel
theorem c1487tlr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tlr.values = true := by
  decide +kernel
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c1487tll c1487tlr (by decide +kernel) c1487tll_closed c1487tlr_closed
theorem c1487trl_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487trl.values = true := by
  decide +kernel
theorem c1487trr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487trr.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c1487trl c1487trr (by decide +kernel) c1487trl_closed c1487trr_closed
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 2) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 19113033217
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3340fc10c3343001000c030f000fc000c1
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc30f30f3cc03fe300c80cf2000f80f33
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 2) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 21673033217
noncomputable def c1489tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c010cc0433f00ffc03001033c03cf0000c000f00c3c003f0
noncomputable def c1489tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf343f0d0c3343ccd0c0343c0d0030403c103f04330d
noncomputable def c1489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16129) c1489tll c1489tlr
noncomputable def c1489trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f233fc8c0f2033c8ccf2330c8c33203f343fcd300c8cf32
noncomputable def c1489trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc003f030fc033f00ff80ffe030f800fe033f80f33
noncomputable def c1489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1489trl c1489trr
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1489t⟩
theorem c1489tll_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tll.values = true := by
  decide +kernel
theorem c1489tlr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tlr.values = true := by
  decide +kernel
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16129) c1489tll c1489tlr (by decide +kernel) c1489tll_closed c1489tlr_closed
theorem c1489trl_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489trl.values = true := by
  decide +kernel
theorem c1489trr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489trr.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1489trl c1489trr (by decide +kernel) c1489trl_closed c1489trr_closed
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 2) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 22953033217
noncomputable def c1490tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc033f0ccfc03ff00f3c33cf0000c030f0cc3c003f0
noncomputable def c1490tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c10fc073f01003043301cc0043c01cf0073301
noncomputable def c1490tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c1490tlll c1490tllr
noncomputable def c1490tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300d03f043fc1cff0433c1033043cc1cf30733c1
noncomputable def c1490tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdcc3343ccdcf3373f0d0cc37330d0fc3430cd
noncomputable def c1490tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211981) c1490tlrl c1490tlrr
noncomputable def c1490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1490tll c1490tlr
noncomputable def c1490trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc8c032330c8c33233f343fcd0cf3733cd03f373fcd
noncomputable def c1490trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33e300f80c3e330f8cff2033c8ccf230fc8003e
noncomputable def c1490trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1490trll c1490trlr
noncomputable def c1490trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffe00ff8c3fe03ff80cfe03cf8cf3e303f8ccfe
noncomputable def c1490trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f00cfcc33f03cfc0c3f0fccf3f33300fccc3f
noncomputable def c1490trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1490trrl c1490trrr
noncomputable def c1490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c1490trl c1490trr
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1490t⟩
theorem c1490tlll_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tlll.values = true := by
  decide +kernel
theorem c1490tllr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tllr.values = true := by
  decide +kernel
theorem c1490tll_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c1490tlll c1490tllr (by decide +kernel) c1490tlll_closed c1490tllr_closed
theorem c1490tlrl_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tlrl.values = true := by
  decide +kernel
theorem c1490tlrr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tlrr.values = true := by
  decide +kernel
theorem c1490tlr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211981) c1490tlrl c1490tlrr (by decide +kernel) c1490tlrl_closed c1490tlrr_closed
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1490tll c1490tlr (by decide +kernel) c1490tll_closed c1490tlr_closed
theorem c1490trll_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490trll.values = true := by
  decide +kernel
theorem c1490trlr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490trlr.values = true := by
  decide +kernel
theorem c1490trl_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1490trll c1490trlr (by decide +kernel) c1490trll_closed c1490trlr_closed
theorem c1490trrl_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490trrl.values = true := by
  decide +kernel
theorem c1490trrr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490trrr.values = true := by
  decide +kernel
theorem c1490trr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1490trrl c1490trrr (by decide +kernel) c1490trrl_closed c1490trrr_closed
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c1490trl c1490trr (by decide +kernel) c1490trl_closed c1490trr_closed
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 24233033217
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f00ff80f33033c803cd300c8003e0c33400c103f0403f0000c030f00c0043ccd
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 25513033217
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd0cf340fc10c3343ccd03fc03001000c030f000fc000c1
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0f33033cc033f000f803fe300c80cf200fc80ffe
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 1257033217
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc003e03ccc0cf30030403cd000c030f00c004c032
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 2) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 1321049297
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec03c3fdcff703230040c100c0cf033330c1
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 9001049297
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0ff703200f8c0100c0cf033300c1
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 15401049297
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fc3fdcff703230040c100c0cf033330c1
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 16681049297
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f00f803fc0c83fdcff4c320304ccc30040cc00c0cf0c3330c1
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 20521049297
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff703200f8c0100c0cf033300c1
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 21801049297
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303ec0ff0320ff73fd00f80c1c304ccc00c0cf03004cc1
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 23081049297
noncomputable def c1500tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8b983b5d5401160eb6130045f7ad84c22e6005755000276adb2c00000000600045800779000015ab5e4004c800743c
noncomputable def c1500tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2000058e01160ad66d4045f6b59b522c80000e0800055af20100080ab619004580002010000000c80400200efcad
noncomputable def c1500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599676116308) c1500tll c1500tlr
noncomputable def c1500trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9940000a9f22e60075ba88b983bd6ea22e7def5ba8045f7b56c200095ab56f800202b56c201160ed5b0800276b56da
noncomputable def c1500trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x173d77bded75cf40003b5d73d001ded75cf40ef7b5c8b803bdab7012c0ed6adc04b77b5ab722e00076adc8b877bdab7
noncomputable def c1500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19327441591) c1500trl c1500trr
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20535400098) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1def41de801def6a0ed7b5a82b5002b5ab40038000), (unpackWindows 5 3 5 0x9922e6022c0020000), c1500t⟩
theorem c1500tll_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tll.values = true := by
  decide +kernel
theorem c1500tlr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tlr.values = true := by
  decide +kernel
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599676116308) c1500tll c1500tlr (by decide +kernel) c1500tll_closed c1500tlr_closed
theorem c1500trl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500trl.values = true := by
  decide +kernel
theorem c1500trr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500trr.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19327441591) c1500trl c1500trr (by decide +kernel) c1500trl_closed c1500trr_closed
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20535400098) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 7721049397
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc043f010c00433cc0ff303c010c33033f00ffc030f0000c00c300f3c03ccc
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f000f8c3f233fc80c3e303c8c33233cc8c03200ff40ffd330c8ccf2
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
