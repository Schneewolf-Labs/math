import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c209M : Machine 4 := unpackMachine4 759109257
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303ccf020c0b30230fb0cdc3c40cdc0c403030c0c0c03c4c02
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 759109277
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f33c08302cc08c3ec3370f10334c0c00c0c3003c7002
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 759109297
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f330fb3023c0b033c3370f10334c0c00c0c3003c4302
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 759109457
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337c3100c0c3030f00f1
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cff020c0b3023c08c3e
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 759109477
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0230fbc0203370cd03c403030c0c3cc3c4302
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 759109497
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf334fccdfc33400cd3c3340ccd003c4333cfccf0303c000c3f030fc0f00cf1
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3cffcf3fc3cc00f33c3cc0cf33c0ccf33efccf8033e00c08303e0ccfbf033
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 823109217
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03e30f80cd00c00f13034302
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 887109217
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80f3033403003c4302
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 2231109217
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff340ccd0cf3400cd0cfc43ff10c33430f133fc000f1333c00030300c0c0f030fc00cf1
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f0c03c330f003ccf3fe3fff80cf33c3f80f3e0fcf8033e0c0f8f03e0ccf8fcfe
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 2) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 15031109217
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333433cd033c400cd0c334f3f03ffc0f0f0000c0f0303f3c000f1
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f0fcfc00f3033cc303f0ccf80f3e00c08303e00cf83f3e
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 1591909217
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0300c03030030c0302000c000f100334303e
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 14391909217
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c0300c0c00c3003340302000c03030003c4303e
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 2) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 2231909217
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xde2ac302026715b36b675000000016c302026715b36fed900009dad9bc4d0267100003ed9026710000b6750000066f156150000066f1b281000000000b6154ce36dad9b7e000000000001804ce36000001804ce3602d9b7e000000000032810000902d9bc4d
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x26715b378b57001330000b8b30013366f158b300009de2ac99b00000c5586483000090016c99b0267100000b2f000055b378aee001330016cdc60013366d6cdc64ce3d02d9b5be4ce3d0000058e000005b378da64ce3ddad9b5be0000002d86483
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21474837902) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0xdad9b02d9b5b37866f15de2ac66d6c0016c5b36b0000b00000), (unpackWindows 4 4 5 0x133026710000900000), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 3) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 3) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 3) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21474837902) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 15031909217
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1338f36fe5d000005b0c08004bf9bc4d0001bc558540048f9bc4d4ce2000f97400000032810001bc6ca0671b8f9b7e00000000060271b80001809c6efe6df80000000b615
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x99ef158b34ce3cde2f5d3388000baf001205b266c004e2ac99b0266002e2cc002f378aee0000b61920c099807cdc6000a00016380007378da60267b7f37180005586483
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103465730) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdbf801f1fcd8f9be6f1bc579b7e2ac02d8002c0018000), (unpackWindows 4 3 5 0x26699c40048000), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103465730) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 120709257
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c4ccf1fc3c700f13c3c40cf1c00c4c30cf0c30c00c000c3c030f003000f1
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3373ccd333340ccdc3337cccd3c33400cdc0334fcf10f3c73cf1ff3c7f0cd
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfb033e0c0f8f332fcccbf03e0ccc8c332f0cc80332ff3343032c0ccb3332
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f30ffcc30f30cf0c3fc30f3cc30c30ff33e3c00f333ef0cf8333e3ccfb30c3
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 120709297
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc330f8f32fcc80030cc80cdc3340f100c300cc3c7332
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 120709357
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f031f0c3030313c0c7c00c000c3c03030030c30c
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd033c400cd3c334f0f13f0c7fc31003c7f0f1
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e00cc8f332fccc8f0320f334fccdff337f032
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcc30c30ff0c30f30ff33e00cf8333e3ccfbf003
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 120709457
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c40cf1003c730f13c3c4c33cf0cf0c03c000c3c030f00f33031
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33343ccdfc3340ccd3333430cdcc337fcf1cf3c4fcf100334f0cd
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f8033efccc8303e3c0f83332cccc8f0323f337fccd00cc8f332
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f30ffcc33c30ff0c30f30ff33efc00f333ef0cf8333e3ccf830c3
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 2) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 120709497
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3340ccd003343cf1cf3c430cdcc3c400f10c3c4c03c000c0c03030cf00cf1
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30c30c33ccfb3003cc30c033e30cf8303ecf33403323c0f8333e
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 184709217
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80cdc3370f100c303103c700d
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330ff320ccb3323cc8c3e
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 248709217
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf8cc3ccfbc3e0cf8f3ec0f8ccd0cc8cf100c00f10334c3e
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1592709217
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c03cc3e3ccbf32330f0cd0ccb0f100c00f10337332
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 14392709217
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f03f30f8f32fcc8cc30cc80cdc3340f100c0c30c3c7332
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 440709257
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30cc8c3e03c40300c300cd
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 440709357
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80f100340cd0c30f0c00c000c3030031
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc33cf8c030cc8f3230fbc03
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 440709457
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e330c33e30fbc3e3cf80cd33340f100c033c33c4332
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 760709257
noncomputable def c235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c7c031003c7c0f1fc030f30c000c3f0303c033f30c
noncomputable def c235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccdfc3340ccdf3337c0cd3f3c7fcf100334f0cd
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c235tll c235tlr
noncomputable def c235trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33efccc8303ecc0f803323f337fccdcc0c8f332
noncomputable def c235trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30c3cff0f30f3cff33e0ccfb333e3ccf8f033
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c235t⟩
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tll.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tlr.values = true := by
  decide +kernel
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trl.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trr.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 760709297
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0cccf3fccb3323cc8c3ec3370f10337c0c00c0c3003c4332
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 760709457
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cd0333400cd033c7fcf13c337f031003c4f03c000c3f0303ccf3f0f1
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f30f3cff33e0ccf8f33efc0cc303efc0fbf0323f337fccd00cc8033e
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 760709497
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd0f334f0cd033c400cdfc334f33cfccf0f03c000c3f030fc0f000f1
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3cffcf3fc0cc30f3fc3cc333e3ccf8303eff334033200cfbf33e
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 2) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 824709217
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cc8c3ef03403003c40cd
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 888709217
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e33cfc3e0cf8f3e333433200c00f10334c3e
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 2232709217
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3334f3cd00334f3f13ffc4f0cd003c7c3f0f3fc3c0f0000c3c030f33c0f0f1
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3cff0f0f3cffffe0c3ccf00fff3f83f3efc3fbf03e00cc8303e0ccfbf3fe
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 15032709217
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333400f100334f0cdff3c3f3f0000c3f030fc3c3fff0
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfc3cf33c0fcf33f0ccf83f3e3ff3403320c0f830f3
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 121509257
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xcc300cc8303e003c4003000c3000cd
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 121509297
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c303e0000c00c3003c400cd000c0000c00c300332
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 121509437
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80c30cc80cd0f34c3e0cf0ff000f0f3000c0c3033c00f1
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 121509457
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3343cf10033430f1000c0033c003c40cf1
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c333e3ccf8f03e0f33403320c0f8033e
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 2) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 121509497
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd0c33730cdcf3c40cf10f3c400cd0c3c4c33c003c4c03c000c0c03000cf330f1
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30f3cc3cc30f30030c30c0cc30ccf8033e30cf8303ecf33403323c0f8f33e
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 1593509217
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c0c3003ccfe30f8f3e3ff83cd0fc40cd0fc00300cc00f003c4332
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 14393509217
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3cf833230f80c30334ff003c4f3000c0c3033c03cd
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 761509237
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff10334f0c03c4cf1c3c33f000c3030ccc0c0c
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cff3ef3fbffef0f833e3f3433230f8f3e
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 761509277
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c83323337cf10337ccd03c7f0cf333c0c00c0c0c3c30cf1
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcccf3fcf80f3f3cc33eccf8c3ec3cb03ef0f8f3e
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 761509437
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc33e3cf83323334fcd30f80f130f0f3cf3c0030f0c3f30ffc00cd
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 761509457
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf30ccfbf33e0c0f8fccd00ccbf03e3c334fcf10033400f1000c0333c3c3c40ccd
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 761509497
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccd3f337f0cd00334f0cd03337f33c003c7f03c000c3f0300ccf00cf1
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf33c3cff0f3033ccf33efccf8033e00cc8303e0ccfbf033
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 2233509217
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f34cf13fc40cdc3c33f000c3030ccc00f1
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3fffe03ccc0f3cfbf3e30fbc3e0cfbcfe
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 15033509217
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc0f330fc33e0cc8c3e3cf8ccd03c40cdf3c0030f0c3f30ffc0fcd
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 182477217
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0xc3e0c0c03003c40cd
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 246637297
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3030308c3e000c0cd00c000c03c4002
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 246637437
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0c230f80f100c0c3000f00cd
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 246637497
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf03300f0c230f8303c0080cdc3340f100c003cc3c40c2
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 246797217
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x200340cdc3340f100c0031c0c70f1
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c003030b0c230fb003
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 1527117217
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f8303033403003c40c2
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 14327117217
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e0c0c0cd00c0c3003c40c2
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 248237277
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf0330f80f2c3c8303c3370f10334c0c00c0c3003c7032
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 248237297
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f30330f80f2c3cb003c3370f10334c0c00c0c3003c4032
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 248237497
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0fc03c3c8c3e0c0f03203370cd03c403030c0c3cc3c40f2
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 7928397217
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3e0c0c0cd00c00f130340f2
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 20728397217
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd3c340cd33343f100c00f003c4c0d
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ff830300fcf3e03c83f230f8cfe
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 248557217
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f8303033403003c40f2
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 1590477217
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0c0c0c3033403003c4c3e
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 2870637217
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f0c0cc3ef0f80c33334cf1033403100c303003c4c02
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 2872237217
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f30f8303030c0cd333403100c3c3003c4c32
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 4150637217
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c00200c00f10334c3e
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 4152237217
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f8303030c0cd00c0c3003c4032
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 9270637217
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33433cd0ffc430f10cfc400cd030c4cff0000c4c0f0000c0c03030fc000f1
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3c00c33fff803030003cf03e3c3f83f020c00833020c0f8f3fe
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 9272237217
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3340c31003c400cd3cfc0fff0000c0f0303c3c00031
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c00c30003c030f0fcc8303e0ff3430320ccc80303
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 14390477217
noncomputable def c277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c0cd00c0c3003c4c3e
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c277t⟩
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  decide +kernel
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 15670637217
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf3c40cd33340f100c303030c4cf1
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfc0c330fbc3e0c0c03f
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 15672237217
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdf3c40cd33340f100c3c3030c4cf1
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfc0c330fbc3e0c0c03f
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 1782637217
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccd0fc40f133c4ff1cfc30f00fc333000c303003c0031
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030c3cffe33fbcfefffbc3e3cf8f023f34c0230fbf3e
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 3062637217
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f34ff133c43f103373f000c733000c3030c3c00f1
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c30ff3f8ffefff8f3efcf8c3e3008f02f0f8cfe
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 8182637217
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1c3c33f000c3030ccc0031
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfefff8303f0f8f3e3008f0230fbf3e
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 9462637217
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1c3c33f000c3030ccc0031
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfefff8303f0f8f3e3008f0230fbf3e
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 10742637217
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd03c4cf13fc70f0cfc033000c3030ccc0031
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3ff3ef3fbffe30fbc3e0008c023c08f3e
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 12022637217
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1c3c33f000c3030ccc0031
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c3fcfefff8003f0f8f3e3008f0230fbf3e
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 14582637217
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc40cd00c40f133c4cf0cfc333000c3030c3c0ff0
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c33ffcfbcfefff8c3ef0f8c020f34fcd3c08f3e
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 15862637217
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1c3c33f000c3030ccc0031
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcfefff8303f0f8f3e3008f0230fbf3e
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 18422637217
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd3f3430d33c4ff103373f000c733000c3030c3c00f1
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0c33f000c303330ff3ef3fbc3e3c08c3e3cfbffe
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 20982637217
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd33343f103c4cf13fc70f0cfc333000c303003c0031
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030cfcffe33fbcfefffbc3e3cf8f023f34c0230fbf3e
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 22262637217
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1c3c33f000c3030ccc0031
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcfefff8303f0f8f3e3008f0230fbf3e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 502797217
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300200334c0cd03034000d30034cc0d003c4cc3130cc4c031000c00031030c4c0f1
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330300c0c33030c00f3c3e0000f3003cc0fb30c20c0f833020f00b3c02ccc083c3e
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 502957217
noncomputable def c292tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1690541ec4000415051500013541454000414628100000000600000000328100009518a040000009515
noncomputable def c292tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16905414f68ca00137b1a3e8004dec68fa4d507b1a3e90541ec405a4d507b1a3293541ec405a00137b1
noncomputable def c292tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2803071518641) c292tlll c292tllr
noncomputable def c292tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000123a8ca001353da3e8004d4f68fa4d5053da3e905414f405a4d5053da32935414f405a001353d
noncomputable def c292tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa32935418aa8fa415062a016935418a805a415062a000aa82a868b4600009a6016800258aa8ca415062a
noncomputable def c292tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672311834) c292tlrl c292tlrr
noncomputable def c292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2803071518013) c292tll c292tlr
noncomputable def c292trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d1ea82a908b47aa0aa42651ea82a9099462a0aa42a328004d8aa8fa001362a2d18a82a909f462a0aa42
noncomputable def c292trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d1e000273994600009ce7d180002739947826aa42651809aa909f46026aa422d1e09aa909f47826aa42
noncomputable def c292trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774707259970) c292trll c292trlr
noncomputable def c292trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d1ea82a14d9462a0a8537d18a82a14c002aa0a8537d1e0002738000012a3030000a828c0cb462a0a853
noncomputable def c292trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d1e09aa14cb47826a853651e09aa14d946026a8537d1ea82a14c002826a8532d1809aa14df46026a853
noncomputable def c292trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737224136787) c292trrl c292trrr
noncomputable def c292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1737180056014) c292trl c292trr
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2815969003050) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2735420a8026a541404a80048000), (unpackWindows 11 3 5 0x147d28ca00b47d1eca3cb47be8c65185a300028000), c292t⟩
theorem c292tlll_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlll.values = true := by
  decide +kernel
theorem c292tllr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tllr.values = true := by
  decide +kernel
theorem c292tll_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2803071518641) c292tlll c292tllr (by decide +kernel) c292tlll_closed c292tllr_closed
theorem c292tlrl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlrl.values = true := by
  decide +kernel
theorem c292tlrr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlrr.values = true := by
  decide +kernel
theorem c292tlr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672311834) c292tlrl c292tlrr (by decide +kernel) c292tlrl_closed c292tlrr_closed
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2803071518013) c292tll c292tlr (by decide +kernel) c292tll_closed c292tlr_closed
theorem c292trll_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trll.values = true := by
  decide +kernel
theorem c292trlr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trlr.values = true := by
  decide +kernel
theorem c292trl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774707259970) c292trll c292trlr (by decide +kernel) c292trll_closed c292trlr_closed
theorem c292trrl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trrl.values = true := by
  decide +kernel
theorem c292trrr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trrr.values = true := by
  decide +kernel
theorem c292trr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737224136787) c292trrl c292trrr (by decide +kernel) c292trrl_closed c292trrr_closed
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1737180056014) c292trl c292trr (by decide +kernel) c292trl_closed c292trr_closed
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2815969003050) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 1783117217
noncomputable def c293tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x95150000000003281000000254628100000a25462810000c525547a82cf560012acd000000000001802cf56000001800000c025547a82cf564a92acd0
noncomputable def c293tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x167a5254957500005551309e90167a000095750167a025495750167a02559ed90167a52559ed9000050255454d000055255454d0167a00003ed900005001309e9
noncomputable def c293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1252589233) c293tll c293tlr
noncomputable def c293trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2cf5d4a92a4e6000b300009d42000b34aa89d422cf5d0012a4e6000055512ad1a0001d025544be000050000048e2cf5d0000048e000050012ad1a0001d525544be
noncomputable def c293trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xb34a92aa6b000ba0000982b000ba4aa8982b000b30012aa6b0167a02554b27000005512a303000004aa8a6170167a00000b270167a52554b27
noncomputable def c293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1221379) c293trl c293trr
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1252562293) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x52554025545512a4a92a0012a4aa8952549025490000900000), (unpackWindows 4 4 5 0x167a000b30000500000), c293t⟩
theorem c293tll_closed : every (GhostNGram.checkLocal c293M c293S 3) c293tll.values = true := by
  decide +kernel
theorem c293tlr_closed : every (GhostNGram.checkLocal c293M c293S 3) c293tlr.values = true := by
  decide +kernel
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 3) c293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1252589233) c293tll c293tlr (by decide +kernel) c293tll_closed c293tlr_closed
theorem c293trl_closed : every (GhostNGram.checkLocal c293M c293S 3) c293trl.values = true := by
  decide +kernel
theorem c293trr_closed : every (GhostNGram.checkLocal c293M c293S 3) c293trr.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 3) c293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1221379) c293trl c293trr (by decide +kernel) c293trl_closed c293trr_closed
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 3) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1252562293) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 8183117217
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33400f1003340c31000c0f030030c03331
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc00ff303c03033c308303e0f0f8c0c3
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 14583117217
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2d78000fd940028fd6655000bbf59954b5e6fdbf2d00000025854b5e0fdbf2d0001eb47cf40002586281af17edfb7600000003281001fbf5a2c00000000180af3200006000078fd68b0af1601fb76000047c6281
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x179eb465ec05a807eb73016bedfadccb5e0fd65c72d78000329c05e00099332d79bf5971c0005a3e303016beb47928000012c303000b68fb868002da32af1000a0001238002812ce1a016a00279280007acc797
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672344817) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xf6fd68f803f6fdb1fb7bf587eb7ad1025800240018000), (unpackWindows 4 3 5 0x2d7802d40028000), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672344817) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 20983117217
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f313ffc00c310ccc4fcf0000c0f0f0033c0f3f0
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc20cc083f023c30833cd00fc400cd00f343fcd
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c296tll c296tlr
noncomputable def c296trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c303c0cc0c33330c3cfe3ff08303e0c3f80303
noncomputable def c296trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffccfff0fffcf3ff00ffc33f03cffc0ff
noncomputable def c296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c296trl c296trr
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296trl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trl.values = true := by
  decide +kernel
theorem c296trr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trr.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c296trl c296trr (by decide +kernel) c296trl_closed c296trr_closed
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 1784237217
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f10337ff000c40f103c3cf000c3c30fcc03f0
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccfe3ff83033cc8c3e0f34fcd30c8f3e
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 3064237217
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f10fc40cdf3c3ff000c3c30fcc0031
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33f8ffe0c0cc3e3f34c323cc8f3e
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 8184237217
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0c0cf323f34c3230f80cd00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 9464237217
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf3e0c0cf323f34c3230f80cd00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 10744237217
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3c3ff000c4f3000c0c30f0c3f30
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30f8f3e0c0cc323334fcd00c8f32
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 12024237217
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c7cf000c3c30fcc3ff0
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0030c0cc3e3f34c323cc8f3e
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 14584237217
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc3ff000c4cf000c3c30fcc3cf0
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30f8f3e0c0cc3233343cd3f34f32
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 15864237217
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1f3c3ff000c3c30fcc0031
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffcfefff8303f0f8f3e30c8f3230fbf3e
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 18424237217
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f10c340cdf3c3ff000c3c30fcc0031
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0ccc33f0cf3e30c8f3230f8003
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 20984237217
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33403103c43f103c3cf000c3c30fcc3ff0
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccfe3ff83033cc8c3e0f34fcd30c8f3e
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 22264237217
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf3e0c0cf323f34c3230f80cd00c40f1f3c0030f0c3f30ffc0ccd
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 1784717217
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff03f30fc0330f8f3e0c0cc323c340cd03c40300cc00313034f32
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 8184717217
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffc0fcc3f00cc3e3cf830330c8f0d03340f100c00313034f32
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 14584717217
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334c0d3c3403100c0c303cc00f1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03f30fc033cc8c3e3cf8303
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 20984717217
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8f0d03343cd03c43f100c00f000c4c0d
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff03f30ffc33ffbc0330f8f3e33f8303
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 566797217
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300300c0c30c2000f8303e3003400cd000c00331003c40c02
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 2102477217
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4ff103340f100c00f00fc0cf1
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3ffbffe0ccccfe3f34c3ef0fbcfe
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 3382477217
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f30fbc3e0ccc0cd00c00f133c4ccd
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 4663437217
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3cf3e30fbc3efcf80cd33340f100c033033c40c2
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 4665037217
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd33343cd33c43f100c03f003c4ff1
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3ffbffe0ccccfe0fc8c3ef0fbcfe
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 5942637217
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf008c3e33340cdc337ccdf3c70f133c4c3100c303003c4c0d
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f003f00fcc3ff3303cf33300cc3333ccf0f3
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 5944237217
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8c3e33340cdc337ccdf3c70f133c4c3100c3c3003c4c0d
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f003f00fcc3ff3303cf33300cc3333ccf0f3
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 8502477217
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330c3fc3e3cfbf3e0334ccd00c00f133c4c3e
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 9782637217
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1c3c33f000c3030ccc0031
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfefff8333f0f8f3e3008f0230fbf3e
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 9784237217
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd33340f133c4ff1f3c3ff000c3c30fcc0031
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfefff8333f0f8f3e30c8f3230fbf3e
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 11062637217
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330c3cf3e30fbc3efcf80cd33340f100c033033c4002
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 11063437217
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc30ff0f8f3efcf8ccd0008cf100c00f10334c3e
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 11064237217
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f3cf8c3ef0fbf3e3334cf10334f3000c0c3003c4032
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 11065037217
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd33343cd33c43f100c00f003c4ff1
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cffefff8333fcf8cfe30fbc3e3cfbcfe
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 14902477217
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffffe0ccfc3e3f34c3ef3f8ccd3fc40cd03c403033c0ff033c43cd
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 16182477217
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f30fbc3e0ccc0cd00c00f133c4ccd
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 18742637217
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdf00bc0d0334ccd03c4cf100c3030f0c7cf1
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33cfcf3f0fbc330cccc3f
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 18744237217
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80cd3337ccd03c4cf100c3c30f0c7c0d
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33cfcf3f0fbc330cccc3f
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 21302477217
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd33343cd33c43f100c00f003c4ff1
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ffbffe0ccccfef0f8f3efcfbcfe
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 22582477217
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3330cffc3e3cfbf3e0334ccd00c00f133c4c3e
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 23863437217
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3330cfcf3e30fbc3efcf80cd33340f100c033033c40c2
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 23865037217
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd33343cd33c43f100c03f003c4ff1
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcffefff8333fcf8cfe30fbc3e3cfbcfe
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 25142477217
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03ffcfbc3e3cf83333334f0d0334cf100c00f13034c3e
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 886637237
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccc333f308c3ecccc0cdc3340f100c300cc3c4cc2
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 886637277
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccfcc230fb33300080cdc3340f100c300cc3c4cc2
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 886637337
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccc230f80f100c0c30c0300cd
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 886637437
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff330ccfcc230fb333c3370f1033703c00c0c3003c4cc2
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 886637537
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e0ccccc203343cd3f0b0fccff0ff000c0cf0c0f00f1
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 886637577
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3333308c3e03c4030c0f00cd
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 886797217
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203370cd300b0f100c303103c700d
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3333ccfc33f308c3e30cc333
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 8566957217
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f3cfbc3eccfbf3ec0f8ccd3308cf100c00f10334c3e
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 21366957217
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2c0f8fcd33343cd33083f13fc40f100c00f033c40cd
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33fcff8ffefffb0fe33f8f3ef0fb33efcfbcfe
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 2167117217
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33c03f33330f83333ccf0cd330b0f100c00f10337cc2
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 8567117217
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc3e0ccc0cd00c0c3003c4cc2
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 14967117217
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccf03fccccc3e0cccf3333080cdc3340f100c0c30c3c7cc2
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 21367117217
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc3333f08c3ec0fc0cd0f34ff000c0cf003c4cc2
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 888237277
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf3330f8cf2f3c8333c3370f10337c0c00c0c3003c7032
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180
