import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c1318M : Machine 4 := unpackMachine4 5953799297
noncomputable def c1318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc8033cfc8c320fc8ff233340f1c3c4ccc00c3c30f333ccd
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1318t⟩
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  decide +kernel
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 5953855297
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4ccc00c3c30f033ccc
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033c0ccff230c83f2cfcbff2
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 5953879297
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7ccc00c3c3033300f1
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033c03fff20fcb3f23fc8033
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 5953895297
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133f4fccff300f1f3303cc00c3c3033333cc
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c00fc03c0cf3fcbff230c83f2cfc8033
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 5953903297
noncomputable def c1322tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d080e75ba972920000e0a1050073aa58292000e674ee50073aa501dc39d6ea5d0c8e7575c0000000ca04003800371400000000601493800018001da39d5d71ca4800399d
noncomputable def c1322tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b5c01ce15e19700738577420000143dae8000384fcba0000e13cee500004838414000120dae84eb7cc200000194e08003ceb76bacba13adf308077000050f
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243180888962) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cea01cc0018000), (unpackWindows 14 3 5 0x1d0cba10cba0d7421971dae01dc03b61051dca8292e5240038000), c1322t⟩
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tl.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322tr.values = true := by
  decide +kernel
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 2) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243180888962) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 5953919297
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cfdf3f4c32f3300f100c3c3033330f1
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc03c0cfffc8033003f0cf
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 6148967297
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc40f13f33fccc3c43cc3333ccc033003003c30f0c3333cc
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfc03c033003c0cf3f383cecf38ff20fcb3f2ffcbfce
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 6158567297
noncomputable def c1325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc43f2cfc70f10fc4ff1ff33ccc3f330f000c00f033300f1
noncomputable def c1325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf003f00fc33cfceff383ce3fcbff2cf38033
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1325t⟩
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  decide +kernel
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 6164967297
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c43ccc003c4cff0000c00f30303c030cc
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3f0ff33003f00330ffc403f203f3b03f3
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 2) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 6174567297
noncomputable def c1327tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31250009de03c140027781f050009de0fc140027780003d123814000000006000003689180000e000e0500780009da8
noncomputable def c1327tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77b6fb874fbde04ee1d31f7813b874563e04ee1d0ef7813b8747c15b6df783f056db7de001de04ee1d1ef7813b874
noncomputable def c1327tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032249376224) c1327tlll c1327tllr
noncomputable def c1327tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ef8013bea901e004efaa4ef8013bea97be004efaa400000032817bdedbee1d3ef7b6fb874c7dedbee1d00005123281
noncomputable def c1327tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x194e0b1f836fbea9000e04edb05ef836fbea9562404efaa407836fbea93be0dbefaa7ef836fbea9
noncomputable def c1327tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3433827647145) c1327tlrl c1327tlrr
noncomputable def c1327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028568103028) c1327tll c1327tlr
noncomputable def c1327trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3df7d7c2fbde9df5f0b1f7a77d7c2563e9df5f08ef7a77d7c200009db6878003a77d7c201de9df5f09ef7a77d7c2
noncomputable def c1327trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82b0000120e0ac277dfca3c14000120f1f7df7d7c23bdf7df5f09ef7df7d7c2fbdf7df5f0958fdf7d7c2
noncomputable def c1327trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32178165698) c1327trll c1327trlr
noncomputable def c1327trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ac276dbd3c494000309cf056db4c2782b004ee4ddf050000c270001b6d120c078000050f01e0da2543ff050000c27
noncomputable def c1327trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfbe1b6dd5bcef86db756f7be1b6dd5bf1f8000956f3be000255bdef8000956ffbe000255bd589000956f
noncomputable def c1327trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2131687300191) c1327trrl c1327trrr
noncomputable def c1327tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520072062083) c1327trl c1327trr
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38163330) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b7d813bdb6fb6d13b6b6890013448c0018000), (unpackWindows 19 3 5 0xac7e0ac2b12c7e1f7c1ef81df001e18fbfef7bdef3bde03bf1257e0a7c1478280038000), c1327t⟩
theorem c1327tlll_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tlll.values = true := by
  decide +kernel
theorem c1327tllr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tllr.values = true := by
  decide +kernel
theorem c1327tll_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032249376224) c1327tlll c1327tllr (by decide +kernel) c1327tlll_closed c1327tllr_closed
theorem c1327tlrl_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tlrl.values = true := by
  decide +kernel
theorem c1327tlrr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tlrr.values = true := by
  decide +kernel
theorem c1327tlr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3433827647145) c1327tlrl c1327tlrr (by decide +kernel) c1327tlrl_closed c1327tlrr_closed
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028568103028) c1327tll c1327tlr (by decide +kernel) c1327tll_closed c1327tlr_closed
theorem c1327trll_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327trll.values = true := by
  decide +kernel
theorem c1327trlr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327trlr.values = true := by
  decide +kernel
theorem c1327trl_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32178165698) c1327trll c1327trlr (by decide +kernel) c1327trll_closed c1327trlr_closed
theorem c1327trrl_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327trrl.values = true := by
  decide +kernel
theorem c1327trrr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327trrr.values = true := by
  decide +kernel
theorem c1327trr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2131687300191) c1327trrl c1327trrr (by decide +kernel) c1327trrl_closed c1327trrr_closed
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520072062083) c1327trl c1327trr (by decide +kernel) c1327trl_closed c1327trr_closed
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 2) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38163330) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 6180967297
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc43f2cfc70f10fc4ff1ff33ccc3f330f000c00f033300f1
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf003f00fc33cffefff83fe3fcbff2cff8033
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 6190567297
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f13f33fcc333003003c30f0f3330f1
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cffe0ffb3fefff80cf
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 6196967297
noncomputable def c1330tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bde04ee1d1ef7813b874fc140027782d250009de001de04ee1d00780009da83c1400277800038003814000000006000006db5180000eda8e051f050009de0
noncomputable def c1330tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe04edb040000065382fbe004efaa6df8013bea955a404efaa4078013bea93be004efaa40000003281b7de04ee1d156f813b8740000da8ca05ef8013bea9
noncomputable def c1330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4327046625396) c1330tll c1330tlr
noncomputable def c1330trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82b0000120e4ac000048355be9df5f0a0ab277dfca3c14000120def7a77d7c2fbde9df5f08077a77d7c200009db6a78003a77d7c23bde9df5f0adf7a77d7c2
noncomputable def c1330trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2df8000956f55a400255bcef8000956f7be000255bfef8000956fb494000309e0ab013b93701e1b6d543df050000c27fc14000309cf05276db57
noncomputable def c1330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32212256015) c1330trl c1330trr
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88494978) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4ef6daa76d0012da8c0018000), (unpackWindows 19 3 5 0xab7e0ab2ad2b7e1f7c1ef81df001e16fbfef7bdef3bde03bed257e0a7c1478280038000), c1330t⟩
theorem c1330tll_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tll.values = true := by
  decide +kernel
theorem c1330tlr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tlr.values = true := by
  decide +kernel
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4327046625396) c1330tll c1330tlr (by decide +kernel) c1330tll_closed c1330tlr_closed
theorem c1330trl_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330trl.values = true := by
  decide +kernel
theorem c1330trr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330trr.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32212256015) c1330trl c1330trr (by decide +kernel) c1330trl_closed c1330trr_closed
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 2) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88494978) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 6200167297
noncomputable def c1331tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ef7813b874fc140027782d250009de07bde04ee1d00780009da8000000006000038003814000fb6d6051f050009de0
noncomputable def c1331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x65382b7e004efaa6169013bea9000e04edb05ef8013bea985be04ee1d000000032810001b6d4a07ef8013bea9
noncomputable def c1331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3158815520884) c1331tll c1331tlr
noncomputable def c1331trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24ac00004833c2c9df7f28f05000048382b0000120edf7a77d7c200009db6a79ef7a77d7c2fbde9df5f0a16fa77d7c2
noncomputable def c1331trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2169000956f7be000255bfef8000956fb7e000255bcf0b013b9377c14000309ff050000c27b494000309c078276db57
noncomputable def c1331tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32212256015) c1331trl c1331trr
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57299842) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9dedb54eda00240018000), (unpackWindows 15 3 5 0x10b7cf0b42d2b7e1f7c1ef800f0b7dff7bdef7da4afc14f8280038000), c1331t⟩
theorem c1331tll_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tll.values = true := by
  decide +kernel
theorem c1331tlr_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tlr.values = true := by
  decide +kernel
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3158815520884) c1331tll c1331tlr (by decide +kernel) c1331tll_closed c1331tlr_closed
theorem c1331trl_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331trl.values = true := by
  decide +kernel
theorem c1331trr_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331trr.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32212256015) c1331trl c1331trr (by decide +kernel) c1331trl_closed c1331trr_closed
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 2) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57299842) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 6203367297
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc43f2cfc70f10fc4ff1ff33ccc3f330f000c00f033300f1
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf003f00fc33cffefff83fe3fcbff2cff8033
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 6206567297
noncomputable def c1333tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ef7813b874fbde04ee1d0077813b874fc140027782d250009de03bde04ee1d00780009da83c14002778000380038140000000060000036a9180000f548e051f050009de0
noncomputable def c1333tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x194e080002465382b7e004efaa7169013bea9000e04edb04ef8013bea97be004efaa40005523281c5be04ee1d0000000328101e004efaa7ef8013bea9
noncomputable def c1333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3158815520884) c1333tll c1333tlr
noncomputable def c1333trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x92b0000120c0006db5483562c9df7f28f05000048382b0000120fef7a77d7c2b7de9df5f08ef7a77d7c2000e9df5f08077a77d7c27bde9df5f0b16fa77d7c2
noncomputable def c1333trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb7e000255bf169000956f3be000255bdef8000956ffbe000255bcf056db5c27562c04ee4dff050000c2701e0daa543df050000c27b494000309e0ac276db57
noncomputable def c1333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32212256015) c1333trl c1333trr
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41343646) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x277b6d53b6b6a90013548c0018000), (unpackWindows 20 3 5 0xc5bf056158b62d2b7e1f7c1ef81df001e16fbfef7bdef3bde03bed257e0a7c1478280038000), c1333t⟩
theorem c1333tll_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tll.values = true := by
  decide +kernel
theorem c1333tlr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tlr.values = true := by
  decide +kernel
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3158815520884) c1333tll c1333tlr (by decide +kernel) c1333tll_closed c1333tlr_closed
theorem c1333trl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trl.values = true := by
  decide +kernel
theorem c1333trr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trr.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32212256015) c1333trl c1333trr (by decide +kernel) c1333trl_closed c1333trr_closed
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41343646) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 6209767297
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c03f3f23fcbff203c70f100c0cccf3303f2
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 7745775297
noncomputable def c1335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03343f2000cccc00c0c3000300f1
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1335t⟩
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  decide +kernel
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 7809775297
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c40cdf33003103c700c3033c3000c0c300030ccc
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cff2ffc8003c3c83f23337ccd03cb3f2
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 7873775297
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0320fc800333300f100c0c3000300cd
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 7937775297
noncomputable def c1338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03343f2000cccc00c0c3000300f1
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1338t⟩
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  decide +kernel
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 8065775297
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03343f2000cccc00c0c3000300f1
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 8193775297
noncomputable def c1340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0320fc800333300f100c0c3000300cd
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1340t⟩
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  decide +kernel
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 8257775297
noncomputable def c1341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03343f2000cccc00c0c3000300f1
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  decide +kernel
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 8385775297
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03343f200ccccc00c0c3000300f1
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 8513775297
noncomputable def c1343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ccc03c70f1003300c00c0c30f0c0ccc
noncomputable def c1343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff200cc3f23337ccd30cb3f2
noncomputable def c1343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1343tl c1343tr
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1343t⟩
theorem c1343tl_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tl.values = true := by
  decide +kernel
theorem c1343tr_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343tr.values = true := by
  decide +kernel
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1343tl c1343tr (by decide +kernel) c1343tl_closed c1343tr_closed
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 8577775297
noncomputable def c1344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337ccc03c70f1003300c00c0c30f0c0ccc
noncomputable def c1344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c03330cfc33cfc8ff23337ccd0fcbff2
noncomputable def c1344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1344tl c1344tr
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1344t⟩
theorem c1344tl_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tl.values = true := by
  decide +kernel
theorem c1344tr_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344tr.values = true := by
  decide +kernel
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1344tl c1344tr (by decide +kernel) c1344tl_closed c1344tr_closed
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 8705775297
noncomputable def c1345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c430c3330fcc03c03f000c0c303cc000c
noncomputable def c1345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf0ccc0f303343f200cc3f3
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tl.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345tr.values = true := by
  decide +kernel
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 8769775297
noncomputable def c1346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03343f200ccccc00c0c3000300f1
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1346t⟩
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  decide +kernel
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 8833775297
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc3340f13333cccc3c700c3033c3000c0c300033c0c
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00f3fcbff200cfcf20fcb0f2f3340f233cb3f2
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 8897775297
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd3330fcc03c400c00c0c303cc030c
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c3f300cc33303cf00f
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 7745783297
noncomputable def c1349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc03403103c70f13030ccc00c0c30f0c3ccc
noncomputable def c1349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03f3f23fcbff203cb0f2c334ccdf3343f2
noncomputable def c1349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1349tl c1349tr
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1349t⟩
theorem c1349tl_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tl.values = true := by
  decide +kernel
theorem c1349tr_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349tr.values = true := by
  decide +kernel
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1349tl c1349tr (by decide +kernel) c1349tl_closed c1349tr_closed
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 7809783297
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc03403103c70f13030ccc00c0c30f0c3ccc
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03f3f23fcbff203cb0f2c334ccdf3343f2
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 7873783297
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03f3f23fcbff203cb0f23337ccd00c83f2
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 7937783297
noncomputable def c1352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c1352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cff2ffc8003c3c83f23337ccd03cb3f2
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1352t⟩
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tl.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tr.values = true := by
  decide +kernel
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 8065783297
noncomputable def c1353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00f03340f20fc803103c4c0c00c0c30333000d
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1353t⟩
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  decide +kernel
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 8193783297
noncomputable def c1354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c1354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00fcfc8ff2ffc80f2c3c8c323337ccdf0c83f2
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1354t⟩
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tl.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tr.values = true := by
  decide +kernel
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 8257783297
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00fc00c0f20fc8c03003403103c4c0c00c0c3033300cd
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 8385783297
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc03403103c70f13030ccc00c0c30f0c3ccc
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03f3f23fcbff203cb0f2c334ccdf3343f2
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 8513783297
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03f3f23fcbff203cb0f23337ccd30c83f2
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 8577783297
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340cd03c70f10034cccf333c3000c0c303030031
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cf00fffcb03330cc3f2cfc80f23337ccdc3c8ff2
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 8705783297
noncomputable def c1359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf00f03c80cd0f343f203c4ccc00c4cf000c0c30303000d
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1359t⟩
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  decide +kernel
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 8833783297
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d03370f100c40f10037c0c3333c3000c0c303033ccc
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf00fcfc8ff2ffc8cf2f3c80f23337ccdc3c83f2
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 8897783297
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3430d03c40310cc43f13330c0c3c3033000c0c303cc0fcc
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f30f3fcf00fc33f0f333cf03303c83f2cccf3f3
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 7684991297
noncomputable def c1362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f200380f100c0c3033300cd
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1362t⟩
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  decide +kernel
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 7691391297
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00c83f200380f100c0c3033300cd
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 7700991297
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f200380f100c0c3033300cd
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 7707391297
noncomputable def c1365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00c83f200380f100c0c3033300cd
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1365t⟩
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  decide +kernel
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 7716991297
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f200f80f100c0c3033300cd
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 7720191297
noncomputable def c1367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3340f1c3c4c0d3333ccc00c0c30f0c0c31
noncomputable def c1367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec03c03ec0f80fecfc8ff2f3370320fcbff2
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1367t⟩
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  decide +kernel
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 7723391297
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334ccc00c0c30f0c3ccc
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc803ec0fb3f2f334c320fc8ff2
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 7732991297
noncomputable def c1369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c33e0fc803ec03c3f13f300f103c003030c0f3033300cd
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1369t⟩
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  decide +kernel
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 7736191297
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f200f80f100c0c3033300cd
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 7681799297
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f2003c0f100c0c3033300cd
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 7681815297
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f03343f2c03cccc00c0c300cc00f1
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 7745823297
noncomputable def c1373tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x849e0029b01f09000a434000e0029b00003a9b48140000000060248c0000180000e000e050f09000a434
noncomputable def c1373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c2405368f4000014da1d3c2405368f4000000328101dea6d2170ef7a9b485c7bdea6d217000029b4281
noncomputable def c1373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2278345947228) c1373tll c1373tlr
noncomputable def c1373trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeda5df08f0900777a27c2401dde8800000653823be0a6d2f25ef829b4bc98490000ef840003685382
noncomputable def c1373trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7be0053654c078014d9533be0053654e4f8000050f3bdeda5df09ef7b6977c201e0000143e1240000c2b
noncomputable def c1373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32135280578) c1373trl c1373trr
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32255986633) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x29b4029a00280018000), (unpackWindows 12 3 5 0x7c247849ef81df001e1093def79def01df09200038000), c1373t⟩
theorem c1373tll_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tll.values = true := by
  decide +kernel
theorem c1373tlr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tlr.values = true := by
  decide +kernel
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2278345947228) c1373tll c1373tlr (by decide +kernel) c1373tll_closed c1373tlr_closed
theorem c1373trl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373trl.values = true := by
  decide +kernel
theorem c1373trr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373trr.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32135280578) c1373trl c1373trr (by decide +kernel) c1373trl_closed c1373trr_closed
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32255986633) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 7809823297
noncomputable def c1374tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x31f62810000063ec7632d8000974dc900000a040000003281000ec7da450003800c7c80000000060372d8000914000e000e450078818a964
noncomputable def c1374tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf19000ca2b01e4063e96cf19001ddd296e4000100c079000060f0000fb14e0a5b90005da23ca800314f4079018acd100000194e08003b1598ca
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416455978673) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x18fb018f001806280018000), (unpackWindows 8 3 5 0xdcb7196e5b91e3201e403c40038000), c1374t⟩
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tl.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tr.values = true := by
  decide +kernel
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416455978673) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 8065823297
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f0c3c03f00303c83f2cc0c0f13330331303003030c0f303c300cd
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 8193823297
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30d0cc40f13f30f0c3330031ffc3f30f3c3c3000c0c303cc0c0c
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03f0c3cf0f30fc00c0f20fc8c323334fcd3ccb303
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 8257823297
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20cc40f10334f0c00c0c303030ccc
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3c00fc03cf03c00cc03cc0f0c3
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 8577823297
noncomputable def c1378tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x653820000000ca0400029b228100000536474003800a6b8000000006000038003714000ea6c9c50077014aa44
noncomputable def c1378tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77014d8cb752e0002eaceea000abab3ba200294de97b80004834a52000120ee948000483bdd2000120c077000050f
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56906626) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x29b2029a00280018000), (unpackWindows 9 3 5 0x52f7752e77500775ee9ba5294a40038000), c1378t⟩
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tl.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378tr.values = true := by
  decide +kernel
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 2) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56906626) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 8705823297
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33103c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3330f340f20fcb0f3
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 8833823297
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc34c0df0340f100c43310034ccc3c33f0c303003030c3c30f033ccc
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc3cf00fc0ccff2ffcb333f3c80f233c8ccdfc340cdf3343f2
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 8897823297
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3340f23f3033103c4c0c3c3033000c0c303cc0ccc
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 7681831297
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3f20f34332c03c0f13330fcc33c003030c0f303fc00cd
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 7745839297
noncomputable def c1383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c30303343f2c03c0f13330fcc03c003030c0f300fc03f1
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  decide +kernel
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 7809839297
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f20c0c0f100c0c3033300cd
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 7873839297
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cdc00c800cd003c700f1c0337300c0c3333030000c030300c03330cc
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc0cc00fc0c0cc3030cc0cc3f23000c03f2c03c8c0f2c0fc80303
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 7937839297
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c303030c00f03c40cd00c0c3033303f2
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 8065839297
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0fc8303c03c0f100c0c3033300cd
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 8193839297
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc3c0320fc830333300f100c0c303cc00cd
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 8257839297
noncomputable def c1389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c0030c0f00f03c40cd00c0c3033303f2
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1389t⟩
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  decide +kernel
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 8385839297
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f30fc33c3330f343f2c03c0f13330fcc33c003030c0f303fc00cd
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 8513839297
noncomputable def c1391tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15dd80039d857776c3e760003800c7c0026a00314f009adb0c53c000f6c31f00003db03814026a3b61ea00003ed8180000000006015d38000180000e000e05009aced87a8
noncomputable def c1391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaaba01cedb6aaee1f3b6d0000063ec74000618fb1d00136c3ed54000000328100016c0ca055ddbe739d8577787ce7615dd8e739d8577739ce762aae8003b1d
noncomputable def c1391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1502567938520) c1391tll c1391tlr
noncomputable def c1391trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2aaece76de20000c7d920eaae8e76de2aaba01db78aaaee1f6de2aabaf9db78800060653820012063eb6aaae8000382aabaf9cedb6aaece73b6d00000194e08004e18fada
noncomputable def c1391trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d54f9db1dd3554e76c774d553b63acd3550076c774d5439db1dd3550000eb34d543b63acc0784ed860f01e03b6183c0783ed860f000187db09d3553ed8eb3
noncomputable def c1391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32212256271) c1391trl c1391trr
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2933075164013) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x4ed87db03b6273b3e761ced87d803b4e737ce639cf0f98073b61f863c0c7db0c00196c0c0018000), (unpackWindows 6 3 5 0x2aae81354d5400240038000), c1391t⟩
theorem c1391tll_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tll.values = true := by
  decide +kernel
theorem c1391tlr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tlr.values = true := by
  decide +kernel
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1502567938520) c1391tll c1391tlr (by decide +kernel) c1391tll_closed c1391tlr_closed
theorem c1391trl_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391trl.values = true := by
  decide +kernel
theorem c1391trr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391trr.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32212256271) c1391trl c1391trr (by decide +kernel) c1391trl_closed c1391trr_closed
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 2) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2933075164013) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 8577839297
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc8c0333033400f100337c0cdfc033300c3c0333030000c030300c03030cc
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03ff00ffc3cc30f33c3ccc00f3cccc3333ccccff033cc0ccf03300ccff333
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 8705839297
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0ccc0cd0fcb00f03c4ccc3f30f3000c0c3003c03f1
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 8769839297
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f0fc8333c03c0f100c0c3033300cd
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 8833839297
noncomputable def c1395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf23337ccd03c4cccf3300cd3c30c0cf033c3000c0c300033f0c
noncomputable def c1395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3f0f3c03f30f0ccc033c0ccff2f3c83f2ffcb333
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1395t⟩
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tl.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395tr.values = true := by
  decide +kernel
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 8897839297
noncomputable def c1396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc33303cf00f0334fcc03c4f3000c0c3033303f2
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1396t⟩
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  decide +kernel
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 7745855297
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c4c0c00c0c30f0c3c0c
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f2c3f4cfdf3f73f2
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 7809855297
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f7ccc00c40f13033c0c00c0c30f0c0ccc
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cff2ffcb003c3c83f233f7cfd03cb3f2
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 7873855297
noncomputable def c1399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c1399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c00c3f233f7cfd00cb3f2
noncomputable def c1399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1399tl c1399tr
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1399t⟩
theorem c1399tl_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tl.values = true := by
  decide +kernel
theorem c1399tr_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399tr.values = true := by
  decide +kernel
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1399tl c1399tr (by decide +kernel) c1399tl_closed c1399tr_closed
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 7937855297
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8003c00f3f233f7cfd0fc8ff2
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 8065855297
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f03f43f2c00cccc00c0c3030300f1
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 8193855297
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f0fcb00330c8cfdf3f7c3203c7c0c3333c3000c0c3030300fd
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 8257855297
noncomputable def c1403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03c3f2c00cc0333300f100c0c3030300fd
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  decide +kernel
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 8385855297
noncomputable def c1404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c4c0c00c0c30f0c3c0c
noncomputable def c1404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c0cc3f2c3f4cfdf3f73f2
noncomputable def c1404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1404tl c1404tr
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1404t⟩
theorem c1404tl_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tl.values = true := by
  decide +kernel
theorem c1404tr_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404tr.values = true := by
  decide +kernel
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1404tl c1404tr (by decide +kernel) c1404tl_closed c1404tr_closed
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 8513855297
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2c0cc3f233f7cfd30cb3f2
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 8577855297
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7ccc03c70f13033c0c00c0c30f0c0ccc
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f03330cfc33cfc8ff233f7cfd0fcbff2
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 8705855297
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03c0fd0ff43f23030ccc00c0c3033c00f1
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 8833855297
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f0fcb03333c8cfdf3f7cf203c7c0c3333c3000c0c3030300fd
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 8897855297
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0fc8ccc3f300f13cc0c0c00c0c300cc0f0c
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f30fc33c3cfcfccff3cccf0f333cf00f
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 7688263297
noncomputable def c1410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f403d03c70f1c0f7ccc30c7c3000c0c303333c31
noncomputable def c1410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33b00f033b0ce333b3f23fcbcfdc3f4cfd0fcbff2
noncomputable def c1410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1410tl c1410tr
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1410t⟩
theorem c1410tl_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tl.values = true := by
  decide +kernel
theorem c1410tr_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410tr.values = true := by
  decide +kernel
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1410tl c1410tr (by decide +kernel) c1410tl_closed c1410tr_closed
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 7691463297
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40f1c3c4c3d3333ccc00c0c30f0c3c31
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec03fff2c038cce0fcb3f233f7cfd00c8ff2
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 7694663297
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0fd0fc8ccef0c40f100c0c303330c3d
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 7707463297
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f7f3103c7cf13330fcc00c0c303cc3c31
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf0c38cce03f40320fc8fce
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 7710663297
noncomputable def c1414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7f3103c7cf13330fcc00c0c303cc3c31
noncomputable def c1414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c30fcc3f0cf3338fce3cf40fd0fcb00f
noncomputable def c1414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1414tl c1414tr
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1414t⟩
theorem c1414tl_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tl.values = true := by
  decide +kernel
theorem c1414tr_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414tr.values = true := by
  decide +kernel
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1414tl c1414tr (by decide +kernel) c1414tl_closed c1414tr_closed
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 7720263297
noncomputable def c1415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f33fbcfef3f40fd33f43f230f7c3103c7c3000c0c303333c3d
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1415t⟩
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  decide +kernel
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 7723463297
noncomputable def c1416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f130f4ccc00c0c30f0c3c31
noncomputable def c1416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccfef3f83f233f7cfdf0cbc3e
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1416t⟩
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tl.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416tr.values = true := by
  decide +kernel
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 7733063297
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c7ff1f0c7f3103c4ccc0f3033000c0c303cc0fcc
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf33f8ffe3cf40fd0fcb00f
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 7736263297
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c4c3df0f4ccc00c0c30f0c3c31
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccfef3fbffdf3f43fd3ff43f2
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 1) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 7739463297
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7f3103c7cf13330fcc00c0c303cc3c31
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf33f83fe3cf40fd0fc8ffe
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 7742663297
noncomputable def c1420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f13cc0ccc00c0c300cc0fcc
noncomputable def c1420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f30fc33c3cf33f8ffe3cf40fd0fcb00f
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1420t⟩
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  decide +kernel
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 7685071297
noncomputable def c1421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03cc0e03f43f20f38ccc03c4c3000c30300330cf1
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1421t⟩
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  decide +kernel
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 7691471297
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4ccc00c0c30f0c3ccc
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fffc8c0ef03b3f2f3f70320fc8ff2
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 7704271297
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f4ccc00c0c30f0c00f1
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc0ef03bc3233f7cfd30c83f2
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 7707471297
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3f20038c0e03c40fd00c0c303330032
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 7710671297
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fc8c0e003c0f100c0c3033300fd
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 7717071297
noncomputable def c1426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fb00ff3f43f230f80f103f7c3000c0c303330cfd
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1426t⟩
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  decide +kernel
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 7720271297
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1f0f4ccc00c0c30f0c3c31
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccfef3f8c3ef3f7c320fcbc3e
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 7723471297
noncomputable def c1428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ec03c3f2f3f7c3230f80f103f7c3000c0c303330cfd
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1428t⟩
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  decide +kernel
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 7733071297
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3f230f800f33300f100c0c3003300fd
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 7736271297
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f230f80f100c0c3033300fd
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 7739471297
noncomputable def c1431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f0fc8c3e03f80f100c0c3033300fd
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1431t⟩
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  decide +kernel
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 7742671297
noncomputable def c1432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3c0cf30f8f3ec03c0f103f433000c0c3033303f2
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1432t⟩
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  decide +kernel
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 7745879297
noncomputable def c1433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3f2000f00f33300f100c0c3000300fd
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1433t⟩
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  decide +kernel
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 7809879297
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f103f40313333ccc03c700c3033c3000c0c300033c0c
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f003ffc8003c03c3f2cfc80f233f7cfdc3c8ff2
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 7873879297
noncomputable def c1435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f303c0320fc800333300f100c0c3000300fd
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1435t⟩
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  decide +kernel
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 7937879297
noncomputable def c1436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3f2000f00f33300f100c0c3000300fd
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1436t⟩
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  decide +kernel
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 8065879297
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3f2000f00f33300f100c0c3000300fd
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 8193879297
noncomputable def c1438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300f303c0320fc800333300f100c0c3000300fd
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1438t⟩
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  decide +kernel
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 8257879297
noncomputable def c1439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3f2000f00f33300f100c0c3000300fd
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1439t⟩
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  decide +kernel
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 8385879297
noncomputable def c1440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3f200cf00f33300f100c0c3000300fd
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1440t⟩
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  decide +kernel
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 8513879297
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c40fd3333ccc03c700c3033c3000c0c300033c0c
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f00cf033c03f3f23fc8c3233f7cfd0fcbff2
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
