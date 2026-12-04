import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1197M : Machine 4 := unpackMachine4 15176237217
noncomputable def c1197tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca06ba880039d801580000a04ac880039d8000000006018538000180d54e0000600ba880039d8
noncomputable def c1197tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1740566ae6baa8003b1dd5740002aa4ac28003b1dd558000143400065d971500013e65c54baa8003b1d
noncomputable def c1197tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106730113) c1197tlll c1197tllr
noncomputable def c1197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaeaa0000e0b55d0073af12b0a0000e0805d4f9975501759765d5755d65d9755d5753e65d5405d0159755017401cf91755d0073e45d5753e66ae405d65d9ab9d5759766ae405d4f99ab9015801cf91755d0159755
noncomputable def c1197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3667098180281) c1197tll c1197tlr
noncomputable def c1197trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaeaaacbb59abaa800ad662eaaacbb59abaa800364e000aacbb498002bb2ed26000bccbb498baa800ad66
noncomputable def c1197trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15801da25c0003b2e4830001ccb920cbaa8e7cd66aeaaecbb598baaf32ed66aeabccbb59abaa8e7cd66
noncomputable def c1197trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801744547174) c1197trll c1197trlr
noncomputable def c1197trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaeaa39f33ac0028e7cceb2eaa39f33acbaaf32ecebaeaaecbb3ac002f32ecebaeabccbb3ac002bb2eceb2eaaacbb3aebaaab2ecebd57401da35ebaa800acb3000a39f32cc05d00768d7000aacbb3acbaabb2eceb
noncomputable def c1197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 801682533555) c1197trl c1197trr
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x39f27cce5d902b201cf9973b2e565c00280018000), (unpackWindows 8 3 5 0xd57402eabaa9755015856140028000), c1197t⟩
theorem c1197tlll_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tlll.values = true := by
  decide +kernel
theorem c1197tllr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tllr.values = true := by
  decide +kernel
theorem c1197tll_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106730113) c1197tlll c1197tllr (by decide +kernel) c1197tlll_closed c1197tllr_closed
theorem c1197tlr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tlr.values = true := by
  decide +kernel
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3667098180281) c1197tll c1197tlr (by decide +kernel) c1197tll_closed c1197tlr_closed
theorem c1197trll_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trll.values = true := by
  decide +kernel
theorem c1197trlr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trlr.values = true := by
  decide +kernel
theorem c1197trl_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801744547174) c1197trll c1197trlr (by decide +kernel) c1197trll_closed c1197trlr_closed
theorem c1197trr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197trr.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 801682533555) c1197trl c1197trr (by decide +kernel) c1197trl_closed c1197trr_closed
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 2) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 15368237217
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffc0e30c8c0e0cfcccd33c7cf103c4030f0c3031c3c7ccd
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 16648237237
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c7cf1f03303100c3030f0c00f1
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc0e30c8cf2f3cbc0e
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 16648237257
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfcc0e33cbcf20cffccdc3c4ccdc0c4030f0c3c0c03c4c32
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 16648237357
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33f3038c3233c803f30340f1c3c7c0c00c3c30c0c4ccd
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 16648237377
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f30c8cf230380f1c3c7c0c00c3c30c0c4ccd
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 16648237397
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf33703100c3c30f0300f1
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3f33cbcf2303bc3f
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 16648237437
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfcc0e33cbcf20cffccdc3c4ccdc0c4030f0c3c3c03c4c32
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 16648237457
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f1333703100c3c30f0f3c31
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfcc0ef0c8cf2f3c833f
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 16648237477
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f1333703100c3c30f0f00f1
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfcc0ef0c8cf2f3c833f
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 16648237557
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f30c8cf230380f1c3c7c3c00c3c30c0c4ccd
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 16648237597
noncomputable def c1208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf33703100c3c30f0f00f1
noncomputable def c1208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3cfff3f33fc33ff3c8c0ef03b33f
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1208t⟩
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tl.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208tr.values = true := by
  decide +kernel
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 18056237217
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfcc0330c8c0e330f0f1c03703100c3c3003c4ccd
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 18120237217
noncomputable def c1210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfcc0e30cb00e330c0f1c3c403100c3c30c0c4ccd
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1210t⟩
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  decide +kernel
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 18376237217
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa39469940004a32d3d000168cb4f4aa28003a1d00012d20a040004b56615015401cb4f40000003281017368ca3a00550000281017201ca3a00000000180514e000060005ccb568b0017328ca3a00005988281
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1fab4654c0078e51953001f194654c0028e5ab2b000128d1e5c0005a347972a9e000e54c000465a403000b196b2880006acc403000bab33288002ead1a652a8a0000e08002800050e000a396b2880550074797
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744823397) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8cb4396a5ab5a32946401cb568c6511ca3ab300018000), (unpackWindows 4 3 5 0x15455140028000), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 2) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744823397) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 18440237217
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff30e303830e330f0f1333703100c3c3003c4c32
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 18696237217
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbc0d3337ccdf0c40f100c3c30c0c70f1
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3ff3ccc3f303bc3333cfc3f
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 18760237217
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcf3f038cf30cfcc323337ccd03c4030f0c3031c3c4c0e
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 19016237217
noncomputable def c1215tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19765c5400065c9281d4f400014340560000281000000006018538000180d4ce00006000000003281
noncomputable def c1215tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4f597666e753d01599b9017597666e753d00009a92b0a000ec74ba98003b1d9ea6000ec7405d01599b9
noncomputable def c1215tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91854613) c1215tlll c1215tllr
noncomputable def c1215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaecbb498002800060e000aacbb498ac28000382d4f55e65d3753d00759f19ea60000e0b53d65d974dd4f40565d3405d65d974dd4f401d791753d57999b9015801d791405d0075e4501740565d3405d579974d
noncomputable def c1215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25056352697) c1215tll c1215tlr
noncomputable def c1215trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ea7ccbb598ba9bb2ed669ea6ecbb598ba9ab2ed669ea6000f558ba9800ad669ea6002b59a7a9ab2ed66
noncomputable def c1215trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd4f401da33c0028ebccb3017401da33c000732e4832ea63af359a7a98ebcd660000ecb920c0560076897
noncomputable def c1215trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2725680180582) c1215trll c1215trlr
noncomputable def c1215trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9ea63af33ac0028ebcceb2ea63af33acba9f32eceb9ea6ecbb3ac002f32eceb9ea7ccbb3ac002bb2eceb2ea6acbb3ae7a9ab2eceb9ea6002b3acba88003adb9ea2000eb6cba9800aceb000aacbb3acba9bb2eceb
noncomputable def c1215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741016091355) c1215trl c1215trr
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 791866662) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x3af2bcce5d902b201d79973b2e565c00280018000), (unpackWindows 8 3 5 0xd4f402ea7a99753015856140028000), c1215t⟩
theorem c1215tlll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlll.values = true := by
  decide +kernel
theorem c1215tllr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tllr.values = true := by
  decide +kernel
theorem c1215tll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91854613) c1215tlll c1215tllr (by decide +kernel) c1215tlll_closed c1215tllr_closed
theorem c1215tlr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tlr.values = true := by
  decide +kernel
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25056352697) c1215tll c1215tlr (by decide +kernel) c1215tll_closed c1215tlr_closed
theorem c1215trll_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trll.values = true := by
  decide +kernel
theorem c1215trlr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trlr.values = true := by
  decide +kernel
theorem c1215trl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2725680180582) c1215trll c1215trlr (by decide +kernel) c1215trll_closed c1215trlr_closed
theorem c1215trr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215trr.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741016091355) c1215trl c1215trr (by decide +kernel) c1215trl_closed c1215trr_closed
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 791866662) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 20552237217
noncomputable def c1216tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x56000028165580000a040045a399b8ef7568e66e3bdd00769f8ef743b466a00028ed1cb000000000601853800018007743b466a3aca8ed1cb0
noncomputable def c1216tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xeda33ee9077b68cfba7bd60003ad907583b45597bd60ed156500011ccfa87bd60076f45000168e5c54ac28003b1dab0a000ec77bd65a39755
noncomputable def c1216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1216tll c1216tlr
noncomputable def c1216trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3bde8ed164eef7a01d9938002800060eeb2a00018381de8ed164eef7b1ccfba4ac28000382077a3b4fba7bde8ed3ee9077b1ccfba6ac28000382
noncomputable def c1216trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1de8eded33ef7a3b7b4cfbdeda2ad33077b1cbb4cfbdec72ed33655801da25c00eda2ad33ef7b68e5938000472e403015801da25c1deda2ad33
noncomputable def c1216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3986921038) c1216trl c1216trr
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114270600937) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5a3900ec3b440018000), (unpackWindows 11 3 5 0x1def41de801deb2bdeb195600acab0a56140028000), c1216t⟩
theorem c1216tll_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tll.values = true := by
  decide +kernel
theorem c1216tlr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tlr.values = true := by
  decide +kernel
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1216tll c1216tlr (by decide +kernel) c1216tll_closed c1216tlr_closed
theorem c1216trl_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216trl.values = true := by
  decide +kernel
theorem c1216trr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216trr.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3986921038) c1216trl c1216trr (by decide +kernel) c1216trl_closed c1216trr_closed
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 2) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114270600937) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 20744237217
noncomputable def c1217tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x14457385452850000d41d75d6035216d20014a000005010000000031404000851135b4801d6035216d2000050d4457280000000000c00a1470000030075848000d6d2187580d485b48
noncomputable def c1217tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x75d2800d47a1452850000070201d75485b7585875d5216dd6175d75485b7585d75800d6dd4900075485b7584075800d6dd4961d28000078d4074a0d445e3561d60035b7525d61d5216dd61
noncomputable def c1217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1154932001) c1217tll c1217tlr
noncomputable def c1217trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x612480000343c014a00351117612200000200dd612000008030000115ce200dd75d0d484a6e208200000200c075d0d484a6e75874000d29b8001d51134a6e61d74352129b9220800000803
noncomputable def c1217trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x7580d44527b75d6000d449edd6120000d253008483511357d87580000127b75d74351e60ac00085115d23b00075445e60ac075d0d47982b61d74351e60add61200352147
noncomputable def c1217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 516895019604011) c1217trl c1217trr
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839054) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0xd485445700350351151134000d0000c0000), (unpackWindows 17 3 6 0x1d75d61d74075d75874001d75d61875801d61d612005298488488208208000205285000140000), c1217t⟩
theorem c1217tll_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tll.values = true := by
  decide +kernel
theorem c1217tlr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tlr.values = true := by
  decide +kernel
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1154932001) c1217tll c1217tlr (by decide +kernel) c1217tll_closed c1217tlr_closed
theorem c1217trl_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217trl.values = true := by
  decide +kernel
theorem c1217trr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217trr.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 516895019604011) c1217trl c1217trr (by decide +kernel) c1217trl_closed c1217trr_closed
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 2) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839054) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 20936237217
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15558cb4f4aa2800391d015401cb4f400049f561500015620a04000598828100012d59854000000328101732d5a2c00550000281000a393eaa00000000180514e0000600000464f180017327d62c000049e3281
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2c65ab2b000168c9e5c0028e5ab2b015401c9e5c0003eac4030001ab3100c0005632797000afab32880028e4f50e000b193d438aa28000382000afac6594002ead1965000a0001438002eaccca2
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22911593789) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1196872d4b5693eb68cab190072d5a2fac63278e4fd598fab00018000), (unpackWindows 4 3 5 0x15455140028000), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22911593789) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 21000237217
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8a000e07405500002810000000ca0400041f3615000ecac2a80003c2b0aa0000000006014538000180000ef9b2a800028e0f9a8
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500707970000f9b100c00032b040300010ac100c000560838200015856074aa2800038200013620e08002800050e
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81352733) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b0acd9583e70ac195800701c1ef9b00018000), (unpackWindows 4 3 5 0x15455140028000), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 2) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81352733) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 21064237217
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf9b100c05500707970000c42100c002800050e0000842100c0004d884032a8a000e0740000003281000107cd8540028e0f9a800000000601453800018001540000a04aa28000382
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41f300e0383df364d88621084200018000), (unpackWindows 4 3 5 0x15455140028000), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 21192237217
noncomputable def c1221tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc33cf00cfc0f3f03fcc00cf0000c0f0303ccc03cf0
noncomputable def c1221tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd33c3430cdcc334c00d300c400f100fc4c30d
noncomputable def c1221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1221tll c1221tlr
noncomputable def c1221trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc300e0c3383cce0ff373fcd00f34c3cd03f373032
noncomputable def c1221trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f00cfcc33f03cfc3f330f0cf3c3303ccf3f33
noncomputable def c1221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c1221trl c1221trr
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1221t⟩
theorem c1221tll_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tll.values = true := by
  decide +kernel
theorem c1221tlr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlr.values = true := by
  decide +kernel
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1221tll c1221tlr (by decide +kernel) c1221tll_closed c1221tlr_closed
theorem c1221trl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trl.values = true := by
  decide +kernel
theorem c1221trr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trr.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c1221trl c1221trr (by decide +kernel) c1221trl_closed c1221trr_closed
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 21704237217
noncomputable def c1222t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf9b120c05500707970000c4a520c002800050e000094a520c0004d894832a8a000e0740000003281000107cd8540028e0f9a800000000601453800018001540000a04aa28000382
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41f300e0383df364d89625294a40018000), (unpackWindows 4 3 5 0x15455140028000), c1222t⟩
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222t.values = true := by
  decide +kernel
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 21768237217
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf1ff3c40cf10f3c73cf1003c4c0f1000c0f030300c7c0f1
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cfff30e00cfcc33fcc038330ecc33730320c038f30e
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 23048237257
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cdcc33400f1303c7c0f13cc33f30c000c0f0300cc30c031
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cff300e00cfcc33f3f3cbfcf2033c83cf2cf3c8300e
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 23048237337
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001480ca050d7d9765e8000abb6a9910d780765e801500000a0405c8076d4c017365db5300006a9018000000000601053800018000016d520500028edaa64
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15001da65c05459769b7000abb4f288a868eda7d22a1abb69f48002800040e000baa410380545b546c12a1a3b2ecf4a86aecbb3d2a0a0000e080028ed3ca2
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225609501) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x176d0edab2ec01dadaa6a905d963b2c0018000), (unpackWindows 5 3 5 0x150d015054140028000), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225609501) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 23048237377
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc337303230cc400f10c334f30c300c4f00c000c0f0300cc300331
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfc0c0e0f03b3c0ecf3c8300ecc3c80cf20f3cb300e
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 2) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 23048237457
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f10c337c031003c4f0f13ccf3f33c000c0f0300ccf0c031
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33ff0cfc300efc038033fcf3c8fcf2cc0c80cf20f3cbfcf2
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 2) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 24520237217
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3b30cdcc0c8300e003c700f1000c0f030300c430cd
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33fcf30c033fc0cfcccc330c380cc3c330c3cc3
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 2) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 24840237217
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b650e0dac92a0a0000e09e82800381d556c000df040050e0dac9b3d00000a04000000328100000000601053800018001500000a04a82800381d
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad9e383648c0540070697b3d001c1a5c0028e0d92302aa01c2cdacaa8070b36000a000103ab67800040e000106c945955b41b253e
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2096615129986) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe038340018000), (unpackWindows 12 3 5 0x556d65540aad6cfad94002acf400a87a0a54140028000), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 2) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2096615129986) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 25096237217
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4d294a4d2a8a0000e08004ba93a35001349d2934004ce94a4d0000000ca04aa2800371d00000000601453800018001540000a04058806ea35
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa375271c0004e949a700014a5269c0028dcd8ab015401b9a5c0003a93697000149b520c0004e9348300014a4d20c00052749a7
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa5293a5293a0dd4752601b80018000), (unpackWindows 4 3 5 0x15455140028000), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 25160237217
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ecc03830cdcc3373032003c4c0f1000c0f030300c7c0f1
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cfffcf300cfcc33f0f3cf3cf33cc3bf30e033ccfcf3
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 12680277217
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050e00014865c580e90194df594a400037d5d29000cdf52a8a0000e08aa28003b9d94a4000369405500002810000000060145380001800000000ca040073290de5
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d2d800ced32a8a003297e52d8000eb30154065205c002b290cab03b60653b0c007329d96e94b6000120e529001d96e94a400265b9d29001d96e03a406765b945b800060f
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2003870718318) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x328ca400060000), (unpackWindows 8 3 5 0x94a4e9480e9000e015455140028000), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 2) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2003870718318) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 20488277337
noncomputable def c1233tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x52d649d200052002d6485083e000b5921480f8002d64850000048b583000000000000c008147000003008051c00000c00000058b58300
noncomputable def c1233tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x203e000b5923c80f4522d678b203d158b59e2c20f8002d648f203d179849e2c0001562d6748203d100001e2c80f44b59278b203d100b59e2c
noncomputable def c1233tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22694698272) c1233tllll c1233tlllr
noncomputable def c1233tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x203e059e6123c20f81279848f203e049e6123c20f81679848f083e001e6123c80f8122d648f083e058b5923c80f8162d648f203e001e6123c
noncomputable def c1233tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x83e06122d65420f81648b595203e05922d65400521848b595000005922d6543e03d649e6110f80f612798443e03cb59e611001485922d654
noncomputable def c1233tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 272743308695620) c1233tllrl c1233tllrr
noncomputable def c1233tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 144999315771964) c1233tlll c1233tllr
noncomputable def c1233tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf80f6122d66c3e014000b59b0f80f0002d66c3e03d648b59b203e02d62d65400000b58b595001482d62d65420f80b58b595052050002d66c
noncomputable def c1233tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x520f79849d8080f4562d635e0520f2d649d803e03cb592760203d100b58d7880f44000035e203d12d648d7880f45e61235e203d148b58d78
noncomputable def c1233tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 272744069650028) c1233tlrll c1233tlrlr
noncomputable def c1233tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2d60c50120f800000140603e0000005010000000031404f80f58b59d801483d22d67600f80f48b59d801483d62d67600014800000501
noncomputable def c1233tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x203e06127553d80f81649d54f401486127553d20f81849d54f401485927553d00000b59d545452050000db1d3e01400036c7483e05927553d
noncomputable def c1233tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1495749909) c1233tlrrl c1233tlrrr
noncomputable def c1233tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 272745346932096) c1233tlrl c1233tlrr
noncomputable def c1233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 567212190651988) c1233tll c1233tlr
noncomputable def c1233trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x83e048b58f493e03cb58d6d1483e000b58f4980f8002d63d24f80f59235b4520f80b59d54f603e02d67553d3e03c000d6d14f80f61235b45
noncomputable def c1233trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1480002cf5980f8127983d2483e059e60f4980f8167983d2603e001e60f4920f8162d63d2603e058b58f4920f8007983d2483e049e60f49
noncomputable def c1233trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 567211780837193) c1233trlll c1233trllr
noncomputable def c1233trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x83e02d62cf5920f81848b3d6603e06122cf5900520b58b3d6603e05922cf5980f80000b3d6401485922cf5920f81648b3d6401486122cf59
noncomputable def c1233trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x520f2d64a02e0001562d62038520f0000202e3e03c000080b8000500b5880e1481400001c08f805000007020001400002038000548b5880e
noncomputable def c1233trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 567211322429273) c1233trlrl c1233trlrr
noncomputable def c1233trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 144998096097113) c1233trll c1233trlr
noncomputable def c1233trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf80f0002d15a3e03d22d680b8520f58b5a02e3e03d62d680b8f80f00b5a02e1483de61280b8f80f7984a02e1483c02d680b8520f48b5a02e
noncomputable def c1233trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x203db00000b373e03cb59e4588815b00000b0f8056c00002c3cf80f592791623e03d848b4568f80f2d62d15a3e03c001e4588f80f61279162
noncomputable def c1233trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 272744803651930) c1233trrll c1233trrlr
noncomputable def c1233trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xf81579848b7714854b5922ddcf8152d648b7714855e6122dde03db58b58b3780f6de6122cde03db00b58b3780f6d22d62cdc00152d648b77
noncomputable def c1233trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3e05562d62ddc001558b58b771485562d62ddc521548b58b771485402d62ddcf81500b58b770005522d62ddcf81548b58b77
noncomputable def c1233trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90206210935) c1233trrrl c1233trrrr
noncomputable def c1233trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 567189847706423) c1233trrl c1233trrr
noncomputable def c1233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 272744069767214) c1233trl c1233trr
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1409511019837) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 6 0xb59e61279649e00079679849e60079858b5922d600b59e6122d648b58b6122d648b0002c0000), (unpackWindows 9 3 6 0x203e020f80f80f1483c01483e0145205000140000), c1233t⟩
theorem c1233tllll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tllll.values = true := by
  decide +kernel
theorem c1233tlllr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlllr.values = true := by
  decide +kernel
theorem c1233tlll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22694698272) c1233tllll c1233tlllr (by decide +kernel) c1233tllll_closed c1233tlllr_closed
theorem c1233tllrl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tllrl.values = true := by
  decide +kernel
theorem c1233tllrr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tllrr.values = true := by
  decide +kernel
theorem c1233tllr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 272743308695620) c1233tllrl c1233tllrr (by decide +kernel) c1233tllrl_closed c1233tllrr_closed
theorem c1233tll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 144999315771964) c1233tlll c1233tllr (by decide +kernel) c1233tlll_closed c1233tllr_closed
theorem c1233tlrll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlrll.values = true := by
  decide +kernel
theorem c1233tlrlr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlrlr.values = true := by
  decide +kernel
theorem c1233tlrl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 272744069650028) c1233tlrll c1233tlrlr (by decide +kernel) c1233tlrll_closed c1233tlrlr_closed
theorem c1233tlrrl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlrrl.values = true := by
  decide +kernel
theorem c1233tlrrr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlrrr.values = true := by
  decide +kernel
theorem c1233tlrr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1495749909) c1233tlrrl c1233tlrrr (by decide +kernel) c1233tlrrl_closed c1233tlrrr_closed
theorem c1233tlr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 272745346932096) c1233tlrl c1233tlrr (by decide +kernel) c1233tlrl_closed c1233tlrr_closed
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 567212190651988) c1233tll c1233tlr (by decide +kernel) c1233tll_closed c1233tlr_closed
theorem c1233trlll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trlll.values = true := by
  decide +kernel
theorem c1233trllr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trllr.values = true := by
  decide +kernel
theorem c1233trll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 567211780837193) c1233trlll c1233trllr (by decide +kernel) c1233trlll_closed c1233trllr_closed
theorem c1233trlrl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trlrl.values = true := by
  decide +kernel
theorem c1233trlrr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trlrr.values = true := by
  decide +kernel
theorem c1233trlr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 567211322429273) c1233trlrl c1233trlrr (by decide +kernel) c1233trlrl_closed c1233trlrr_closed
theorem c1233trl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 144998096097113) c1233trll c1233trlr (by decide +kernel) c1233trll_closed c1233trlr_closed
theorem c1233trrll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trrll.values = true := by
  decide +kernel
theorem c1233trrlr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trrlr.values = true := by
  decide +kernel
theorem c1233trrl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 272744803651930) c1233trrll c1233trrlr (by decide +kernel) c1233trrll_closed c1233trrlr_closed
theorem c1233trrrl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trrrl.values = true := by
  decide +kernel
theorem c1233trrrr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trrrr.values = true := by
  decide +kernel
theorem c1233trrr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90206210935) c1233trrrl c1233trrrr (by decide +kernel) c1233trrrl_closed c1233trrrr_closed
theorem c1233trr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 567189847706423) c1233trrl c1233trrr (by decide +kernel) c1233trrl_closed c1233trrr_closed
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 272744069767214) c1233trl c1233trr (by decide +kernel) c1233trl_closed c1233trr_closed
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1409511019837) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 20488277377
noncomputable def c1234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3bc3f30c8c0e0c380f1c3c4ccc00c3c30c0c4cfd
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1234t⟩
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  decide +kernel
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 20488277537
noncomputable def c1235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f03ff0cffc333f0000c0f0300cfc00ff0
noncomputable def c1235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4c031003c40ffccc3f003fc30ff0cffc
noncomputable def c1235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1235tll c1235tlr
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffff33ff0ffff30ffcc0fcf03f0cffc33cecc0c8300e03ff430fdcc3f4c3fd33ff43fce
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1235t⟩
theorem c1235tll_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tll.values = true := by
  decide +kernel
theorem c1235tlr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tlr.values = true := by
  decide +kernel
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1235tll c1235tlr (by decide +kernel) c1235tll_closed c1235tlr_closed
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 20488277577
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f703103c70f1c3f0cfc00c3c3003f3cfc
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ff3ce3f38c3f3fc8c0e30c83f2cfc83ce
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 24456277217
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd30cb0fd33f43fd03c70f100c3c30c0c40fd
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff30ffc3f0f0f3c33f0c0ff
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 24520277217
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xce30c8c0e0ff70fd33f703200f40f1c3c7c3000c0c30c0c40fd
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfff33fc0ffc3fc3ff30ff3c33f0cc030f3b3ce0f0fc3f
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 24776277217
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22b9bf18ca82800b9d7001ab9bf16c0540173797000a000103905a800058f000ab9bec8c0004df88c52a0a000ea740004df88b50000000ca040000000180414e00006000540000281000137d9a54a828000382
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2e6b9bc0058000), (unpackWindows 4 3 5 0x15054140028000), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 24840277217
noncomputable def c1240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f1f3c0ff000c3c3033c3ff0
noncomputable def c1240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb3320ff73fdc0f70fd33f4ffd
noncomputable def c1240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1240tll c1240tlr
noncomputable def c1240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc030f0f3c3cc38ccec038c0e0c38fce
noncomputable def c1240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c1240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1240trl c1240trr
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1240t⟩
theorem c1240tll_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tll.values = true := by
  decide +kernel
theorem c1240tlr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tlr.values = true := by
  decide +kernel
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1240tll c1240tlr (by decide +kernel) c1240tll_closed c1240tlr_closed
theorem c1240trl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trl.values = true := by
  decide +kernel
theorem c1240trr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trr.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1240trl c1240trr (by decide +kernel) c1240trl_closed c1240trr_closed
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 25096277217
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32303bcfd3ff7ffd03c70f100c3c30c0c4cfd
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccffcfccff3ffcfcff
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 25160277217
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f38ccef33bc32cff4c323038cfdc0f70fd03c4030f0c3031c3c7cfd
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffff330ff3f330cc3f33fcc0ff
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 25416277217
noncomputable def c1243tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c3c30c0c70f1
noncomputable def c1243tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c1243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1243tll c1243tlr
noncomputable def c1243trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcffce333bcce3f38c33
noncomputable def c1243trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c1243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c1243trl c1243trr
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1243t⟩
theorem c1243tll_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tll.values = true := by
  decide +kernel
theorem c1243tlr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tlr.values = true := by
  decide +kernel
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1243tll c1243tlr (by decide +kernel) c1243tll_closed c1243tlr_closed
theorem c1243trl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trl.values = true := by
  decide +kernel
theorem c1243trr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243trr.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c1243trl c1243trr (by decide +kernel) c1243trl_closed c1243trr_closed
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 2568293297
noncomputable def c1244tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c1244tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7031cf30fccff300f1
noncomputable def c1244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1244tll c1244tlr
noncomputable def c1244trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff43fdcff4ffdc3f4cfd00f703d03f7cfd
noncomputable def c1244trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cfce3038ccef33bfce
noncomputable def c1244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1244trl c1244trr
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1244t⟩
theorem c1244tll_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tll.values = true := by
  decide +kernel
theorem c1244tlr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tlr.values = true := by
  decide +kernel
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1244tll c1244tlr (by decide +kernel) c1244tll_closed c1244tlr_closed
theorem c1244trl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244trl.values = true := by
  decide +kernel
theorem c1244trr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244trr.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1244trl c1244trr (by decide +kernel) c1244trl_closed c1244trr_closed
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 3848293297
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e033cc32c3c4cfd0038031c0c43cc00c3c30cf300f1
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 7688293297
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f1033c400f1f0f30c031303c7c33000f300330000c0f03030cc0c3cc
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033cf30ecc038330efcc3b30fdcc0cbfcf1cf3c4fcf10c3f4300e
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 10248293297
noncomputable def c1247tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30ff0ffc03ccf3c03f000c3c3033c33f0
noncomputable def c1247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcfc4ff1ffc70f1ff3303103c43f1
noncomputable def c1247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1247tll c1247tlr
noncomputable def c1247trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8c320ccb332cff4ffd33f7cfd0ff7ffd
noncomputable def c1247trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cfce3038ccef33bfce
noncomputable def c1247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1247trl c1247trr
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1247t⟩
theorem c1247tll_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tll.values = true := by
  decide +kernel
theorem c1247tlr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tlr.values = true := by
  decide +kernel
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1247tll c1247tlr (by decide +kernel) c1247tll_closed c1247tlr_closed
theorem c1247trl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247trl.values = true := by
  decide +kernel
theorem c1247trr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247trr.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1247trl c1247trr (by decide +kernel) c1247trl_closed c1247trr_closed
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 15368293297
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4fccff33031c3303cc00c3c3003333cc
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0e00fc0fff3f4c32c3c4c3d33f7c32
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 16648293297
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e03ff0f133f4c32cf3303100c3c300f300f1
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 20488293297
noncomputable def c1250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f13f33fccc0c70f1
noncomputable def c1250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1250tll c1250tlr
noncomputable def c1250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfdc0f70fd33f43fd
noncomputable def c1250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffffce333bcce3f380ff
noncomputable def c1250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1250trl c1250trr
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1250t⟩
theorem c1250tll_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tll.values = true := by
  decide +kernel
theorem c1250tlr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tlr.values = true := by
  decide +kernel
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1250tll c1250tlr (by decide +kernel) c1250tll_closed c1250tlr_closed
theorem c1250trl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250trl.values = true := by
  decide +kernel
theorem c1250trr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250trr.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1250trl c1250trr (by decide +kernel) c1250trl_closed c1250trr_closed
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 21768293297
noncomputable def c1251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c1251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f13f33fccc0c70f1
noncomputable def c1251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1251tll c1251tlr
noncomputable def c1251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfdc0f70fd33f43fd
noncomputable def c1251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffffce333bcce3f380ff
noncomputable def c1251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1251trl c1251trr
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1251t⟩
theorem c1251tll_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tll.values = true := by
  decide +kernel
theorem c1251tlr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tlr.values = true := by
  decide +kernel
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1251tll c1251tlr (by decide +kernel) c1251tll_closed c1251tlr_closed
theorem c1251trl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251trl.values = true := by
  decide +kernel
theorem c1251trr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251trr.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1251trl c1251trr (by decide +kernel) c1251trl_closed c1251trr_closed
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
