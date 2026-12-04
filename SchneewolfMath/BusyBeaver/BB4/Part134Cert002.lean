import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c224M : Machine 4 := unpackMachine4 18625531477
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd00304f0fdfc3f7f03c000c3f0300ccc0333c
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcf03ffc0fc0c3300c08f0c2fc0ccf0f3
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 22465531477
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff308302fc0803303f4f3c0304f3000c0c3030f3c02
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 705531497
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc333c3cc0302fc3f40cfdfc0cc333c003043330000c3f030fc0f0f0fd
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 2) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 708739217
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc040c10fc33f0f004f3003c0c3000c3030ccc30f0
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c380330c08c0e0c38c3d3cf4fc1f3043c1ff040fd
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 5831939217
noncomputable def c228tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc07001f0073013cc3f3000c0c30f0c0cf0
noncomputable def c228tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdf0f4f3dc307cc130f7f3d
noncomputable def c228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c228tll c228tlr
noncomputable def c228trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3bf02303bc0e0c0b302cff4c02f008f02
noncomputable def c228trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0ff0cc33300cf03330cf333
noncomputable def c228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c228trl c228trr
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tll_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tll.values = true := by
  decide +kernel
theorem c228tlr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tlr.values = true := by
  decide +kernel
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c228tll c228tlr (by decide +kernel) c228tll_closed c228tlr_closed
theorem c228trl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228trl.values = true := by
  decide +kernel
theorem c228trr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228trr.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c228trl c228trr (by decide +kernel) c228trl_closed c228trr_closed
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 8391939217
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf307f0103070c1c007c0100c0c303cc3301
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038f0e00cc3023cf40fd3008f02
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 18631939217
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3301f3c3001f004f3000c0c30f0c3f30
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3cf7f3d03f4c3d03070c1f307c3d
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e3c0bf02303bc023ff7ffd3008302
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccc03f30ffc33fc3803330ccf33
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 21191939217
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3043c1fc040c1c307001f004f3000c0c3003c3301
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcf023038f0e03f4c02ff04c3d3cf4302
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 718339237
noncomputable def c232tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30730c1cc03000c1c0304f330fccc03330000c0c030cccc0300c
noncomputable def c232tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3f4fcfd333f7ccfd0f3f7f33d033f7333dfc304333d3ccf70cfd
noncomputable def c232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c232tll c232tlr
noncomputable def c232trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3bf30ef0c38330eccc38030ec0c38c30200c0b0302f0c08c30e
noncomputable def c232trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3f03cffc33003cf00f30f0cf3c33c30cccc33f30ccfc33
noncomputable def c232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c232trl c232trr
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c232t⟩
theorem c232tll_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tll.values = true := by
  decide +kernel
theorem c232tlr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tlr.values = true := by
  decide +kernel
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c232tll c232tlr (by decide +kernel) c232tll_closed c232tlr_closed
theorem c232trl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232trl.values = true := by
  decide +kernel
theorem c232trr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232trr.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c232trl c232trr (by decide +kernel) c232trl_closed c232trr_closed
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 718339277
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fd303f7c0fd3c0f4f0c1cc0f4333dfc007300c3c004f030000c330300ccc000c1
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccc0f30c0ccc033f00cf30330cc3b300e3c0380302033f4c0020c03b330e
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 718339297
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333d00304f0c1cc0f7300c000c330300ccc0f001
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3ccc38c033030cf300e033f403020c038330e
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 2) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 718339337
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303dcc0f4f00100304f0c10ccc0c00c000c03030cc0c3300c
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33303cc330eccc38c03300c08300e003f4c0fd033f7300e
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 718339497
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f7c0fdfc0f4f0c1cc0f4333dfc007303c3c007f030000c330300ccc000c1
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccc0f3f00cf330e300ccf033fc03b300e3c0380302fc3f40cfd0c038330e
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 718339537
noncomputable def c237tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fc3c007f3f0cc0f0c0fc0cfc333f0000c330300ccc0f3f0
noncomputable def c237tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f7c0fd3c3f7f0fdfc0f4333d00304f0c1cc0f4c0fd
noncomputable def c237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258049) c237tll c237tlr
noncomputable def c237trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffff43ffdcfff4fffd03ff4cffdccff4f3fdfcff7cffd
noncomputable def c237trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303ccc033f00cc0c33fc038330e0c03b300e3c03b330e
noncomputable def c237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c237trl c237trr
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 7 3 2 0x3f3f30fc300), c237t⟩
theorem c237tll_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tll.values = true := by
  decide +kernel
theorem c237tlr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tlr.values = true := by
  decide +kernel
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258049) c237tll c237tlr (by decide +kernel) c237tll_closed c237tlr_closed
theorem c237trl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237trl.values = true := by
  decide +kernel
theorem c237trr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237trr.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c237trl c237trr (by decide +kernel) c237trl_closed c237trr_closed
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 724739237
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0e3c380fd30f4f3d0c080c1f007f013cc003030c03300033cc1
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 724739257
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f004301fc0400c00c0c303cc0001
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0e3c3800230f4f3d03f4302
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 724739277
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0e3c380023cf40fd0c0bcc1fc040c1003003030c0f30f004c3d
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 724739297
noncomputable def c241tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c0ccc0300c0c30030000cc0030300c0c3c333303ccc33030000c030300ccc330f0
noncomputable def c241tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfdcccf4f33d3c0f4303dcc0f4333d3c30400c1c0304f0010f0333c0cfc007f0c1
noncomputable def c241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52236) c241tll c241tlr
noncomputable def c241trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ec0c08c30230ff403fdc0ff403020f3f70cfd333f730fd303f430fd033f73cfd
noncomputable def c241trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33300ccf03330f0cf0c33330cf3c33300cc0033c00cf330e3c038330e3cc380c33
noncomputable def c241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c241trl c241trr
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c241t⟩
theorem c241tll_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tll.values = true := by
  decide +kernel
theorem c241tlr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlr.values = true := by
  decide +kernel
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52236) c241tll c241tlr (by decide +kernel) c241tll_closed c241tlr_closed
theorem c241trl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trl.values = true := by
  decide +kernel
theorem c241trr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trr.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c241trl c241trr (by decide +kernel) c241trl_closed c241trr_closed
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 724739337
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333038f0e03f4c3d3cf43020307c01fc04f3000c0c300033cc1
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 724739357
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc0400c00c0c303cc0001
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0e3c3800230f4f3d03f4302
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 724739377
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0e3c380023cf40fd0c0bcc1fc040c1003003030c0f30f004c3d
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 724739397
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333038f0e03f4c3d3cf43020307c01fc04f3000c0c300033cc1
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 724739437
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333038f0e03f4c3d3cf43020307c01fc04f3000c0c3000f3cc1
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 724739457
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f004f01fc0403c00c0c303cc0c01
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0e3c3830230f4f3d03f400e
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 724739497
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf4c3df0f40c1f007f01f304c3cf3c003c3cc003030c3c30fcc3c3c
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f0ccf3300ccf0efc38c33303bffd0c0bcfd03f4cfd3ff7c0e
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 724739537
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1f007f0103040f000c0c303cc003c
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0e3c380fdff04c3d3cf4302
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 724739557
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333038f0e03f4c3d3cf43020307c01fc04f3000c0c3000f3cc1
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 724739577
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f40c1f307c013cf3f3cfc07c3c00f0c3c3cc003030c033033c033c
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccfcce00cc0ce3c3bf0e3338c0e0c080c233f4f3dfcf40fd0ff7c0e
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 727939217
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf304f01fc040c10004c0100c0c303cc3c01
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330038c0e3c3800230f4f3d03f4302
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 731139217
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0e3c3830203f40020038c3d0307cc1f00403030c0f30fc04f3d
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 5854339217
noncomputable def c254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133c3c01fc04f3000c0c30f0c3f30
noncomputable def c254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4f3df304c3df0f7f3d
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c254tll c254tlr
noncomputable def c254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0e303bc0e3c38f02cff4302cc0bf02
noncomputable def c254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303c333c0ccc33f0cf333
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c254t⟩
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tll.values = true := by
  decide +kernel
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tlr.values = true := by
  decide +kernel
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254trl.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254trr.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 8414339217
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c380330c08f3d03f4c0ef307f010304f3000c0c30f004c3d
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 18654339217
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7f3d03f7c3df304c3d3cf7f01f3c3c013cc003030c3c30fcc00c1
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f3cccc33f0cff33fc3bc0e3c383023ff7ffd3038033
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 1) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 21214339217
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1fc040c1f3040f000c0c303cc3c01
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0e00cc30230f4f3d03f4c0e
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 1) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 750339237
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cc0c333c3ccf33e00c08333efccf8333d3c307f0c1fc0300030f00c03330003040cfd
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 750339277
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc33cf0f030f3000c0c30f0c3f30
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f3dfcf4c3dfc040c1f307c3d
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fb302c30b002f3f4ffdfff4302
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccf33fcccc333cfbf3e00cfc33
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 750339297
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03f4f0fdfc0f4f0c1cc0f4333dfc007f00c3c007f030000c330300ccc000c1
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc333c3ccf033cccfbc033fc0ccf03efc0f8303e033f40302cc0f8333e
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 2) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 750339337
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7cc130f7f01fc33c010304c0cf3c000c3cc003030c3c30fcc3c0c
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cff33fcfbc3e3cf80330c08ffdfff4cfdfcf40fdf3f4c3e
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 750339497
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3d0307c01fc07cc1f0f3f30f3c3c3000c0c303cc3f3c
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccfcf300ccf3efcfbc3330fbffd0c0bcfd03f4cfd3ff7c3e
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 750339537
noncomputable def c263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf03f0ffc3c3c3cc3f3000c0c30f0c3cf0
noncomputable def c263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1fc040c1f307ffcf3f03fc3ff3c01
noncomputable def c263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c263tll c263tlr
noncomputable def c263trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff7f3d30f7c3d3cf40fd
noncomputable def c263trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cff3e30fbc3e3cf8033
noncomputable def c263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c263trl c263trr
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c263t⟩
theorem c263tll_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tll.values = true := by
  decide +kernel
theorem c263tlr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tlr.values = true := by
  decide +kernel
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c263tll c263tlr (by decide +kernel) c263tll_closed c263tlr_closed
theorem c263trl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263trl.values = true := by
  decide +kernel
theorem c263trr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263trr.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c263trl c263trr (by decide +kernel) c263trl_closed c263trr_closed
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 756739237
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c01fc0400c0c300cc3cc00f000c0c300cc03f0
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc30230f8f3e30f4f3df3043c1ff040fd
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 756739257
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc10f040c13c07f0133040cc3004f3000c0c3003c3c01
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf803300f8c3e0cf8f3d03f4c3dff0403d0cf4302
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 756739277
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf07f010307cc103c00cc00c0c303cc3c01
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f833e3cf830230f4f3d03f403e
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 756739337
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3e3cf80fd30f4f3d0c080c1f007f013cc003030c03300333cc1
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 756739357
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304301fc040cc00c0c303cc3c01
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3e3cf800230f4f3d03f4302
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 756739377
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330f8f3e03f4c3d3cf43020307c01fc04f3000c0c300333cc1
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 756739437
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x307c01fc04cfcfcf00fcf3f3c3cf3c0c3c3cc003030c3c30fcc0f3c
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333cfbf3e30fbffd0c0bc3ef3f40fd33f4f3d30f7c3dfcf4ffd
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 756739457
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330f8f3e03f4c3d3cf43020307c01fc04f3000c0c3003f3cc1
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 756739477
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3330f8f3e03f4c3d3cf43020307c01fc04f3000c0c3003f3cc1
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 756739537
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1f007f0103043f000c0c303cc00fc
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3e3cf80fdff04c3d3cf4302
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 756739557
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f0103040fc00c0c303cc3c01
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3e3cf80fdff04c3d3cf4302
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 756739577
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc3fc00fc33f0cf000c0c303cc03f0
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3043c1ff07f013ff3ffcf0040c1
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3020ff4ffdfff4cfd3cf7f3d03f7cfd
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333ffbffe00cff3e30fbc3e3cf83fe
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 759939217
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80330c08f3d03f4c3ef307f010304f3000c0c30f004c3d
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 763139217
noncomputable def c277tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307c01fc04cf000c0c303cc0ff0
noncomputable def c277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3dff04c3df0f7f3d
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c277tll c277tlr
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccfffe00cc3fe33fbcfe3ffbf3ef0f8f3e0f08ffdfff430230f80fe
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c277t⟩
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tll.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tlr.values = true := by
  decide +kernel
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 8446339217
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf3e00cc3023cf40fd30fbcc1fc040c13cc003030c0330f004c3d
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 9726339217
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf307f010307c0100c0c303cc0301
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e00cc3023cf40fd0008c3e
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 11006339217
noncomputable def c280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf80330c08f3d03f4c3ef307f010304f3000c0c30f004c3d
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c280t⟩
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  decide +kernel
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 12286339217
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd03f4cfd3cf4c3df0f7f3d0307c01fc04f3000c0c3033c3cc1
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3fc0f0c3ff0f003c0330cccf3e30fbc3efcf8c0f
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 16126339217
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cf80330c08f3d03f4c3ef307f010304f3000c0c30f004c3d
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 17406339217
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cf80330c08f3d03f4c3ef307f010304f3000c0c30f004c3d
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 21246339217
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1fc040c1f3043f000c0c303cc3c01
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e00cc30230f4f3d03f4c3e
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 22526339217
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c1f307c0100c0c303cc3f01
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcf3e00cc30230f4f3d03f4c3e
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 23806339217
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b9a8003631baf201b2af40000c93ba50000f8cee9579a8003631001317c666000000032010000000060000480649980012c7c66601758003611
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b9abe2fcc5002e0191736b9a8d8fcc505d6f8bf31579abe2fcc5cd7317c6af41758d8fcc5baf2c7c6af735cb1f1abdbaf317c6af579a8d8fcc5
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3529524038333) c286tll c286tlr
noncomputable def c286trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ebcb1f17d6cd72c7c5f5800bc5f17aebaf201b1f5b35c806c7d6000117c4c0800b806c7ae002f17c573400000643020000c7c4c0800bb1f17ae
noncomputable def c286trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x179abe2f8e7ae6af8be39d79a8d8f8e7ae6a363e39c175be2f8e70000363e37c0003e2f8dfcd7317c5f580000c864830000f89920c1758d8f8e7
noncomputable def c286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3211769354198) c286trl c286trr
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3139376589) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8be2c7c5f178d8f00d801900018000), (unpackWindows 7 3 5 0x19ae6ebc8017ae6abcd41758000), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3529524038333) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286trl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286trl.values = true := by
  decide +kernel
theorem c286trr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286trr.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3211769354198) c286trl c286trr (by decide +kernel) c286trl_closed c286trr_closed
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3139376589) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 708747217
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f003c30f00fc333000c303030c0f30
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303830e3c380fd33043c13f04302
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 5831947217
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c1300f700c13000400c130304f3300c3c03330000c03030cccc330f0
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x302c0c083002c0ff4c3fdcc0083cfdcf3f70cfdc03f40cfd333f403fd
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c288tll c288tlr
noncomputable def c288trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33c30cc00330c33b30cec00cc330eccc38f3020cc0b33020c038f30e
noncomputable def c288trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fcf03f0c0f3003c0c0f3303cc3330003c03330f0cf3c33c0ccf000f
noncomputable def c288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c288trl c288trr
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288trl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288trl.values = true := by
  decide +kernel
theorem c288trr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288trr.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c288trl c288trr (by decide +kernel) c288trl_closed c288trr_closed
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 8391947217
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3c380333c08c020c08c0ec3073010304f3000c0c30c0040fd
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 18631947217
noncomputable def c290tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03df000400c1303043330000c0f030fc0c0f0f0
noncomputable def c290tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f002ccff730023c0080cfdcc3f4f0fdfc3f433fd
noncomputable def c290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c290tll c290tlr
noncomputable def c290trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0333c33b30333c0cff00e0cc0b33023c038330e
noncomputable def c290trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc3f3c0fff03f030fc303f0cccf3333f00ff303f
noncomputable def c290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c290trl c290trr
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c290t⟩
theorem c290tll_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tll.values = true := by
  decide +kernel
theorem c290tlr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tlr.values = true := by
  decide +kernel
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c290tll c290tlr (by decide +kernel) c290tll_closed c290tlr_closed
theorem c290trl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trl.values = true := by
  decide +kernel
theorem c290trr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290trr.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c290trl c290trr (by decide +kernel) c290trl_closed c290trr_closed
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 21191947217
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1cc040c1c3040f000c0c303cc3001
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0e00ccf0203f4c020c08c0e
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 718347237
noncomputable def c292tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c10c304300ccc03000c1cccc0f330000c0c0300ccc3f330
noncomputable def c292tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c08fcfdff3f40302f33f43cfd033f70cfd333f73cfd
noncomputable def c292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c292tll c292tlr
noncomputable def c292trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf330e3cc3bf30e30c3bc30ef0c08030ec0c38330e
noncomputable def c292trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03cc00f3c03ccc0f3cf0ccfc33330cfcc330f0cffc33
noncomputable def c292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199731) c292trl c292trr
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c292t⟩
theorem c292tll_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tll.values = true := by
  decide +kernel
theorem c292tlr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlr.values = true := by
  decide +kernel
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c292tll c292tlr (by decide +kernel) c292tll_closed c292tlr_closed
theorem c292trl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trl.values = true := by
  decide +kernel
theorem c292trr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trr.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199731) c292trl c292trr (by decide +kernel) c292trl_closed c292trr_closed
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 718347277
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fd033f4c0fdf03f430fd0ccc3300c000c330303c0c000c1
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cc3033cc0cc0c330cc38c03300c0b300e3c03bc033
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 718347297
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33303cc330e00c0b300e300cc00c1303f43330000c33030cc0300cfd
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 718347337
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f7300c003043330000c03030cc0c0c00c
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303ccc033030cf300e033f403020c038330e
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 718347377
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c1003f7f330cc03000c10ccc33330000c03030cc0c0f330
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcfd00c083cfdcf3f4fcfdc33f4ccfd303f7c0fd033f7ccfd
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c296tll c296tlr
noncomputable def c296trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30ec00cc330eccc38f30ef0038300e30c0bc3023003b300e
noncomputable def c296trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03ccfc33ff0ccc0f3f30cc3c33030cf0c33330cf3c33
noncomputable def c296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c296trl c296trr
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296trl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trl.values = true := by
  decide +kernel
theorem c296trr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trr.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c296trl c296trr (by decide +kernel) c296trl_closed c296trr_closed
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 718347437
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd00304c0fdf03f43330000c330303c0c3303c
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3300cfc033030ccf00e033f40302cc038330e
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 718347457
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f3300cc0c33cc03803020c038330e303f4f001003043330000c33030cc0f00cfd
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 718347497
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f4c0fdf03f4f0fd0ccc3303c000c33030fc0c000c1
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3f00ccf033030cc330e00c0b300efc038c033
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 718347557
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33303cc330e00c0b300e300cc00c1303f43330000c33030cc0f00cfd
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 724747297
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c03033000ccc3c0000c3003333303ccc33030000c030300ccc030f0
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f70cfd003f700fd303f4c30c00304030c330303c0cc0c3300c1
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199692) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30e0c338330e0c03b300eccc380302c0c0b03fd0f3f403fd30ff4c302
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf00f300ccf033330ccf0c33330ccc033000cf0033030cc3c33
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199692) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 724747497
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfdfcf3c3c3cf00c100f3f30f3c3c3000c0c303cc0c3c
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccfcf3f0cc03330ccf33fc3bc0e3c383023ff7ffd303bcce
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 740747237
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f400c13c307f0c13c3c3f0f0000c3c0300ccc3f00c
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33fccf8f0fefc3f8333e3cff7f3fd00c08f33e
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 2) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 740747297
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f4f0fd00307c0fd0c3f433303c3c0f030000c33030fc0c3f00c
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c033030cff03e0ccf8f0fe00c0b303e033f433fdccff4f03e
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 740747337
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c030400c3033c0c3cc3f3000c0c30f0c3cf0
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe00cfc3e3cfbf3efff430233f7cfd3ff4c3e
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 740747457
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x307cc1fcf3c01fc07f30f3c3c3000c0c303cc3c3c
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe00cfc3e3cfbf3efff430233f7cfd3ff4c3e
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 740747497
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdfcf00c103f7f30f3c3c3000c0c303cc3c3c
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33f3cfcfe00cfc33f0f8f3efff430230fbf3e
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 740747537
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffc0ff0ffc33f3c3cfcf3cfc0fc3f30f3c3c3000c0c303cc3ff0
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8033fcfbc3e3cfbcfe0c08ffdfff4cfd0f040fdf3f4c3e
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 743947217
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf803303f430230fbf010304f3000c0c30f007cc1
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 750347237
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f3030ccf0f33ccf803020ccfbf33efc30400c13c3043330000c3c030fc0300cfd
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 750347277
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3cff033030cc333e00c0bf03e3c0cc0cfd3c3f7f0fdfc0300030fc0c0333000307c002
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 2) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 750347297
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fd00307c0fd3c3f43330000c33030fc0c3f00c
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f33c0cff033030cc333e00c0b303efc0fbc033
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 750347337
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ccf0f3033f403020ccf8f00cfc030000c000c033300c03000c1
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 750347377
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f3fc0cc0c33fc0f803023c0f8333efc3f400c13c3f43330000c3f030fc0300cfd
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 750347437
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccf0f30ccf80302fc0fbf033fc3f400c13c3f43330000c3f030fc0f00cfd
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 750347457
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3cff033030cff03e00c08f03e0ccfbf0fd00304f0fdfc0f00030fc0c03330fc0040cfd
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 750347497
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccf0f30ccf80302fc0fbf033fc3f400c13c3f43330000c3f030fc0f00cfd
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 2) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 750347537
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff03ffc0cff0f3fcfcff3f03c3c3f03f30000c0333003fc3f0fc
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfccfff30fcf80c333c3cc030203c080fc1ffff000c1033f4333e
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 2) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 750347557
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccf0f30ccf80302fc0fbf033fc3f400c13c3f43330000c3f030fc0f00cfd
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 16126347217
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7cc130f4f3df007f0100c0c303cc00c1
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00ccc3f3cfcc3e0c0bf02f308f3e
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 1988755217
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f003c30f00fc333000c303030c0f30
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f0c38033303c0fd33043c13f04302
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 1991955217
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3070f0cfc333000c303030c0f30
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c033303c3020f04fc103f430e
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 2004755217
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c033303c3023f040fd0c380c1c3c33f0ccc0030c0c0c303cc0cc1
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 2007955217
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1c3c33f0000733000c303030c0f30
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c033303c3023f040fd000830e
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 2011155217
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3070f0cfc333000c303030c0f30
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c033303c3023f040fd000830e
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 2014355217
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c033303c3023f040fd0c380c1c3c33f0ccc0030c0c0c303cc0cc1
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 2023955217
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c033303c3023f040fd0cf80c1c3c33f0ccc0030c0c0c303cc0cc1
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 2027155217
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc133070f00fc33f0ccc0f3000c303030c00f0
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c033303c30f3308fc23f040fd0c0833e
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 2036755217
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc103c30f0cfc333000c303030c0f30
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c033303c3020f04fc103f433e
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 2039955217
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c033303c3023f040fd0cf80c1c3c33f0ccc0030c0c0c303cc0cc1
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 3265555217
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c10c07301030400100c0c303cc3001
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c00f303cf020008c020c08033
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 4548755217
noncomputable def c332tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c13c3c3f0f000304f330000c300300ccc3f330
noncomputable def c332tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c302fcff4030230c0833fd0f3f4fcfdff3f4f3fd
noncomputable def c332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c332tll c332tlr
noncomputable def c332trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33330f0ccfc33ff0cfc00efcc08c0c2f03080c33
noncomputable def c332trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf3cc3ff30f3c33ffc0ffcccc3c0f3f03c330f
noncomputable def c332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c332trl c332trr
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c332t⟩
theorem c332tll_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tll.values = true := by
  decide +kernel
theorem c332tlr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tlr.values = true := by
  decide +kernel
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c332tll c332tlr (by decide +kernel) c332tll_closed c332tlr_closed
theorem c332trl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332trl.values = true := by
  decide +kernel
theorem c332trr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332trr.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c332trl c332trr (by decide +kernel) c332trl_closed c332trr_closed
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 4551955217
noncomputable def c333tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3c00010c04f3000c0c30f0c3f30
noncomputable def c333tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302fff4002c00bcfd03f70fd33f4ffd
noncomputable def c333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c333tll c333tlr
noncomputable def c333trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cf00e3c0bf02c30b30e
noncomputable def c333trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cf0ffc3cc0ffccc00fc03fc0f
noncomputable def c333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c333trl c333trr
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c333t⟩
theorem c333tll_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tll.values = true := by
  decide +kernel
theorem c333tlr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tlr.values = true := by
  decide +kernel
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c333tll c333tlr (by decide +kernel) c333tll_closed c333tlr_closed
theorem c333trl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333trl.values = true := by
  decide +kernel
theorem c333trr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333trr.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c333trl c333trr (by decide +kernel) c333trl_closed c333trr_closed
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 4558355217
noncomputable def c334tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03f430fdc0307f0f00030400fdfccc03330cccc0f030000c03030fc0c0f0f0
noncomputable def c334tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc002f0008f3fd0cff733fdfcff7ccfd3f3f40cfd3c3f7f0fdc33f7fcfd
noncomputable def c334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c334tll c334tlr
noncomputable def c334trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c33f30cff033cc0ccf033030cfc00ec00ccc0c2c0c0bc302f03083033
noncomputable def c334trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33f330ffc03c330ffcc3ff3330c03f3333ff0cc33333ccccf00f
noncomputable def c334tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c334trl c334trr
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c334t⟩
theorem c334tll_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tll.values = true := by
  decide +kernel
theorem c334tlr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tlr.values = true := by
  decide +kernel
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c334tll c334tlr (by decide +kernel) c334tll_closed c334tlr_closed
theorem c334trl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trl.values = true := by
  decide +kernel
theorem c334trr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334trr.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c334trl c334trr (by decide +kernel) c334trl_closed c334trr_closed
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 4564755217
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0083023ff4cfdf3f7ffd0307f30f3c3c3000c0c303cc00fd
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0ff33fc0ffcccc0f3c3cc33f0cf30ec30b00e00ccf33
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
