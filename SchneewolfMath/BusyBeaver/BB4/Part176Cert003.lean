import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c227M : Machine 4 := unpackMachine4 8935045397
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800058e000ae93963800049c32810157174aae4ab28000302000b78ba4b00558000281000000006000003a4e180000a98ba4b00000003281
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1571bc5d5cabade378b35d5804c6eed75646f1bbb00011749c5cab2800989b2aeb78b99296530000483015604c5c5cabaa6378b3
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737298015818) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f1ba6378ba51bc4098ba4ebc5c98b80048000), (unpackWindows 5 3 5 0x1575015655940028000), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737298015818) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 11495053217
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0020c0fbf3f10cfc4f3f1fc03400f13c3c4f031000c3c030fc0c7f0f1
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cf3c3cff0f30cf3cf0fefc3f8ff3e03cf83f3effcfbc033
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 15335045237
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcf3c0cccf30fffc0203c70f1f330030c030cccf0c4c3e
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 15335045277
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080f1c3c4c3100c0cccf333c31
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcf330fb03333cc3ff
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 15335045337
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001890ca04abac751d5c2aea0027570abaa751d5c01560000a04002c75cc2c015604eb9500006b98914000000006000007312180000a9d730b0055ea3ae54
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16d7013a8f35b5da8ea3ccab6a751bbb2aca0026e6c055ea37ab72adb1d46eecab6c75c762594c000120c002f31258e2aca0000c08002800058e2ada9d71d880558137a97
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23064053449) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x23ae275cd47404eb5cc73128ea29d440048000), (unpackWindows 5 3 5 0x156d015655940028000), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23064053449) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 15335045377
noncomputable def c232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33c7cf1f00bc3100c0cccf3300f1
noncomputable def c232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3cc3ff3fff0330cf8f3efcf8cf3
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c232t⟩
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  decide +kernel
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 15335045477
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff30f80f1f00bcfc00c0cfcf0c7c3e
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 17895053217
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3c7c0df0080f100c3030f0c4cf1
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccf333fbcfec0cfcf3
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 21735045237
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc3ff33c3cc03f330fccc033003cc000c0000c00330c3cc
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffcf0f3fc3cc33fffc008303e3c0c400f1c03c7c033
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3c3f0cc00), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 21735045497
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ff0cffcf3ff3c3cc303ef00cff0f3003c7fffc3c0c43ffc000c00ffc3fff3f002
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 20519397277
noncomputable def c237tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00cfc0f3f003fc0f0f0000c0f0300c3c003f0
noncomputable def c237tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3cd3c33403cd0cf340ff13c030f031003c430cd
noncomputable def c237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c237tll c237tlr
noncomputable def c237trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f0cff83ffe300fff0020ff34ffcdf0008303e
noncomputable def c237trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffc0fff33ffcc3ff303ffc0ff00fffc3ff
noncomputable def c237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c237trl c237trr
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c237t⟩
theorem c237tll_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tll.values = true := by
  decide +kernel
theorem c237tlr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tlr.values = true := by
  decide +kernel
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c237tll c237tlr (by decide +kernel) c237tll_closed c237tlr_closed
theorem c237trl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237trl.values = true := by
  decide +kernel
theorem c237trr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237trr.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c237trl c237trr (by decide +kernel) c237trl_closed c237trr_closed
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 23079397277
noncomputable def c238tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf033f30303033000c0c30f0c0f30
noncomputable def c238tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337cf10337f313c33f0cf0c40f1
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c238tll c238tlr
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfff3ef0f8f3e00ffcc2c308cc2fc0b002f00b3020308c3e
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c238t⟩
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tll.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlr.values = true := by
  decide +kernel
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1319437277
noncomputable def c239tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc030c0f0f03c0f00c3c0c3f030000c0c030f00c000f0
noncomputable def c239tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f100fc433f13cfc4f0f1fc0c400f10c3c7f0f1
noncomputable def c239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c239tll c239tlr
noncomputable def c239trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03efc008303e3c0fbf0cdfc03430cd3c337c002
noncomputable def c239trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f00c3c330f3cc3cf00f3c3fbf0fe0c03ff00f
noncomputable def c239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c239trl c239trr
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c239t⟩
theorem c239tll_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tll.values = true := by
  decide +kernel
theorem c239tlr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tlr.values = true := by
  decide +kernel
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c239tll c239tlr (by decide +kernel) c239tll_closed c239tlr_closed
theorem c239trl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239trl.values = true := by
  decide +kernel
theorem c239trr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239trr.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c239trl c239trr (by decide +kernel) c239trl_closed c239trr_closed
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 2599437277
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc002fc008303e3c0c400f1000c0f0303c03030cd
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 3879437277
noncomputable def c241tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040002e192814cd20019930054c330cb84cd30cc32e005480002814cd345c32e00005170cb8015345c32e005480145b00000000060005480066144cd200516c00004330cb8
noncomputable def c241tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4cd2b866704054e6199c14cd20a2e706699e619b2501520a2e704054ae199c1000b9866c94a99ae19b259a66b866c96699828bb25000a0a2ec94a99828bb25000ab866c94a99e619b25
noncomputable def c241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107057793) c241tll c241tlr
noncomputable def c241trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a5cb86616a6972e1985a9a5c0a2e168007028b85a2a5c0a2e1680072e1985a2a6600512b8a960000a1a9a58000286a69980003024cd20002744a928000302000a000123a69980144ae
noncomputable def c241trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1530cd9d3d334c33674f015345d9d3c000517671700010cd9c5d334d17674f2a670cc139a699d1704e6000b0cc1398002d1704e62a5d986616a697661985a2a6745c139a699c3304e6
noncomputable def c241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986107482) c241trl c241trr
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319869979073) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1986570c8014866145c01458000), (unpackWindows 6 3 5 0x269995334cd202a40028000), c241t⟩
theorem c241tll_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tll.values = true := by
  decide +kernel
theorem c241tlr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlr.values = true := by
  decide +kernel
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107057793) c241tll c241tlr (by decide +kernel) c241tll_closed c241tlr_closed
theorem c241trl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trl.values = true := by
  decide +kernel
theorem c241trr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trr.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986107482) c241trl c241trr (by decide +kernel) c241trl_closed c241trr_closed
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319869979073) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 7719437277
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c334fc313cc30f0313ccc4f3303c0300c30000c0f0303f0c0fc0c
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3e00c3ffcc2fc30bccc20c0fbc302fcc0bcc02f000bf002ff00bc0c2
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 8999437277
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cd3ccc400f1030c4f30c3c0c4fc3103030f3303c0300c30000c0f0303f0c0fc0c
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0c0f83c3ef330bc0c2fc30bfcc20cc080302f0c0bcc02f000bf002ff00bf302
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 10279437277
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd0f334f3313c0c4fc31003c4f00c3f030fc30000c0f0303ccc0f30c
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3e00c3ffcc2fc30bccc20c0fbc302fcc0bcc02fc0080c02ff00bc0c2
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 15399437277
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c7f031003c430f13c033f00c000c0f030fc0c0f031
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff03e00cfc333ffc008303e3c337f0cdf0008f03e
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 16679437277
noncomputable def c246tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cd345d178005480002814cd2001993000051745e0015345d17800005170c3c015345c30f005480145b00000000060005480066144cd200516c1334d170c3c
noncomputable def c246tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x152ba2e745334ae8b9d14cd20002744054828b9d14cd20a2e744002ae8bb252a66ba2ec94a99828bb250000ba2ca04002828bb259a660a2ec96699ae8bb25
noncomputable def c246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c246tll c246tlr
noncomputable def c246trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a700a2e90a69c028ba422a6745d12ba699d1744ae00300a2e908a9980144ae9a6600512b8a960000a1a9a660000c08002800048e9a580002868002d1744ae
noncomputable def c246trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54d1767cf4cd345d9f3ca97ae8b85a9a5eba2e16800051767972a5e0a2e16a697828b85a2a70ba2e90a69c2e8ba42001e0a2e168007ae8b85a
noncomputable def c246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3270031938) c246trl c246trr
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726520562434) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x51740028ba2c1458000), (unpackWindows 6 3 5 0x269995334cd202a40028000), c246t⟩
theorem c246tll_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tll.values = true := by
  decide +kernel
theorem c246tlr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tlr.values = true := by
  decide +kernel
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c246tll c246tlr (by decide +kernel) c246tll_closed c246tlr_closed
theorem c246trl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246trl.values = true := by
  decide +kernel
theorem c246trr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246trr.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3270031938) c246trl c246trr (by decide +kernel) c246trl_closed c246trr_closed
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 2) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726520562434) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 21799437277
noncomputable def c247tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2828bb252e620a2ec9400000032810000bb3ca040003ecf281cc5200516c3314800664c000000006000548006614015200516c00548000281
noncomputable def c247tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8e62bb3ed9731cbecf8d9000abb3ed94b98aecfb650172bb3e36731caecf8d9cc52000274405c828b8d9cc720a2e36405cbecf8d9
noncomputable def c247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446120762149) c247tll c247tlr
noncomputable def c247trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb45db2fa2960000a1a2e6200512ba39880144ae8a660000c08002800048e2e62fb3ed96398becfb652a4a0000c08a960000a1a
noncomputable def c247trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcc7367d9f1c05cd1767c7cc7345d9f1c05cd9f67c78e6367db2f800051767978e6345db2f8002d9f6cbe2e6367db2f800059f6797
noncomputable def c247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 796936072382) c247trl c247trr
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736951141) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x167da8bb00147d9ebb3c1458000), (unpackWindows 8 3 5 0xcc7202e63989731cc5202a40028000), c247t⟩
theorem c247tll_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tll.values = true := by
  decide +kernel
theorem c247tlr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tlr.values = true := by
  decide +kernel
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446120762149) c247tll c247tlr (by decide +kernel) c247tll_closed c247tlr_closed
theorem c247trl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trl.values = true := by
  decide +kernel
theorem c247trr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trr.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 796936072382) c247trl c247trr (by decide +kernel) c247trl_closed c247trr_closed
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736951141) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 23079437277
noncomputable def c248tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00c00cc0f330fccc0fc30000c0f030fc0c3fc30
noncomputable def c248tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf331fc0c4fc31ff0c7f30c3f033fc0c3cc30f031
noncomputable def c248tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c248tlll c248tllr
noncomputable def c248tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00dff3c4300d3c0340cf1003c4f0f1fc3c4fcf1
noncomputable def c248tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd0c334f0cdfc334f30d3f037fc0d0cc37f30d
noncomputable def c248tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c248tlrl c248tlrr
noncomputable def c248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c248tll c248tlr
noncomputable def c248trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c2f0c0bf3020030bcc02ff337c002fc00bfc02
noncomputable def c248trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33e0f0fbfc3e0ccf8303e0330bccc2ff30bf03e
noncomputable def c248trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c248trll c248trlr
noncomputable def c248trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303f3f3fbfcfe000fc0cfe0c3f8f0fefc3f83cfe
noncomputable def c248trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f00cfc333f3ccfcfc3ffc0fc0c3f0f0fffc3f
noncomputable def c248trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c248trrl c248trrr
noncomputable def c248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c248trl c248trr
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xfcf0c0), c248t⟩
theorem c248tlll_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tlll.values = true := by
  decide +kernel
theorem c248tllr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tllr.values = true := by
  decide +kernel
theorem c248tll_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c248tlll c248tllr (by decide +kernel) c248tlll_closed c248tllr_closed
theorem c248tlrl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tlrl.values = true := by
  decide +kernel
theorem c248tlrr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tlrr.values = true := by
  decide +kernel
theorem c248tlr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c248tlrl c248tlrr (by decide +kernel) c248tlrl_closed c248tlrr_closed
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c248tll c248tlr (by decide +kernel) c248tll_closed c248tlr_closed
theorem c248trll_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trll.values = true := by
  decide +kernel
theorem c248trlr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trlr.values = true := by
  decide +kernel
theorem c248trl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c248trll c248trlr (by decide +kernel) c248trll_closed c248trlr_closed
theorem c248trrl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trrl.values = true := by
  decide +kernel
theorem c248trrr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trrr.values = true := by
  decide +kernel
theorem c248trr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c248trrl c248trrr (by decide +kernel) c248trrl_closed c248trrr_closed
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c248trl c248trr (by decide +kernel) c248trl_closed c248trr_closed
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 7719517277
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17b9d13c4b5000a9e36eb57b980144b50001780ca0405580002810000000ca04002828dbad015744e1db0055d13c6b80157c4f1ae005580067140000000060000036f018001560051ae0055f13876c
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2af60a2713cabda789c4f000146de05cab70289e622adc9e2798800071b78172af60a36778002b6f058e2adc0002868ab28000302015746df704055f1b7dc1000a0001638abda78d9de
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1630461478069) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1c4f289e71b7a36e0051b78278d051a9e241448000), (unpackWindows 4 3 5 0x2af602ac0028000), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 2) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1630461478069) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 10279517277
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c3f4fc313fc30f0313fcc4ff303c0300c30000c0f0303f0c0fc0c
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f803cff0f0bf3c20c0f80f02f3c0bcc02f000bf002ff00bff02
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 15399517277
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc002fc008303e3c0c400f1000c0f0303c03030fd
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 16679517277
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f7c0020c3f4f03dfc0f4f0fdfc0c7f00c3c0c7f030000c0f0303c03000f1
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc03ff3c3fff0ff0cffcf0fefc3fbf03e0c0f8f03e0c3f830ff
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 20519517277
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff4f3fd03fc430fd3c3f40fcc3c0c40ff0000c0f0303c03000f1
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc3fff0fff803ff0cffc03fe0cffbf0023fff7c0020c0f80ffe
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 23079517277
noncomputable def c254tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f13ffc4f031003c40cf103cc0f00c000c0f030fc0c3f00c
noncomputable def c254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00083ffd3fff7fffd0cff4f3fd0c3f4f0fdfc3f7f3fd
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c254tll c254tlr
noncomputable def c254trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffbf3fe03ff83ffefc3f833fe03f08303e0fcf8f3fe
noncomputable def c254trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3ff3c3fff0ff00ffff3ff
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c254t⟩
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tll.values = true := by
  decide +kernel
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlr.values = true := by
  decide +kernel
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trl.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trr.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 231365297
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fb003f00bcf10008c3ec3c7c3103c4c0c00c3030f030cf1
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 551365297
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf003300bc0230fbc3103c4c0c00c000cf030002
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 8295365297
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300c003c00fc03f00bc3103c4c0c00c000cf030c3e
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 10855365297
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0080f10008c3100c0c0cf033c31
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc0330fbc3ec00fc03
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 743413297
noncomputable def c259tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c3c033f00c0c030f330fccc3300c0ccc0c330f0cc00330000c33030c0cc33330
noncomputable def c259tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf1033c70cf13c3c400f1c03c7f0f13c0c4f30cfcc30330c30c33c30cccc33f031
noncomputable def c259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c259tll c259tlr
noncomputable def c259trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0023f337fccd0f334cccdf33373ccd03334c0cdf0334fcf10f3c73cf1ff3c70ccd
noncomputable def c259trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf3c33ccccf3f03cf00f3303cc0cf3f00cff33e300cf333efc0f8333e3ccf800f3
noncomputable def c259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c259trl c259trr
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c259t⟩
theorem c259tll_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tll.values = true := by
  decide +kernel
theorem c259tlr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tlr.values = true := by
  decide +kernel
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c259tll c259tlr (by decide +kernel) c259tll_closed c259tlr_closed
theorem c259trl_closed : every (GhostNGram.checkLocal c259M c259S 2) c259trl.values = true := by
  decide +kernel
theorem c259trr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259trr.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c259trl c259trr (by decide +kernel) c259trl_closed c259trr_closed
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 2) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 743421297
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f31fc33c310cc430ccc30c0c00c0c30f030f0c
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cfcc230fb033c337c0203c70f10334cc2
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 743501297
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d03f4ff10fc73f1ffc7c3103c4c0c00c0c30f0330f1
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffec0cfcfe30f8cfe3ff8ffdfff43fd33f7cfdcff7c02
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 2535365297
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f0c40f1c3c40cc00c0c0cf0330cc
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3c00fc0cccf3f3cc3cf
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 8935365297
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc33cff00ccf0f300fcc00f1fc0080f0c000c0f00c3c0c4303e
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 39365337
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80f1f00bc0c00c000c3033c31
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 231397357
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c30303033c31
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330fbc3e000c002c034c0df037c02
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 551397357
noncomputable def c266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc3e000cc02f034002f00800df0c40f1f0300300030c0c00c4c0d
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c266t⟩
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  decide +kernel
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 1191397357
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0df3c400dfcc4031f0c40f13c33c0c0c3000c00c03303033f0c
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333c0cc333fcfbc3e3cf8033f3080c23308f02300bc02fc08c3e
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 1319437357
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0020c0f800f1000c0f00c3c0c4300d
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 2599437357
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0003c300d0c00bf002000c4f031000c0000c3c03000f1
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 3879437357
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0000bf0020c0f800f1000c0f00c3c0c4300d
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 7719437357
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff0020c0f800f1000c0f00c3c0c4300d
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 8999437357
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0003c300d0c00bf002000c4f031000c0000c3c03000f1
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 10279437357
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0000bf0020c0f800f1000c0f00c3c0c4300d
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 16679437357
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e000fc300d0c00bf002000c4f031000c0000c3c03000f1
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 20519437357
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc30fc0c00c30f00c000c000f0000300c0c
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4f331003c4fc31000c4f031030c40331
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c275tll c275tlr
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fc30fe000fc303e0c30bf0c20f0f833020f00bfc020c008f00d0f034fc0dfc00bf302
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 21799437357
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff0020c0f800f1000c0f00c3c0c4300d
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 23079437357
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c037f00d3c3c40cf10c034f031fc0c4f00c000c00330fc03000f1
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03ffc3f8003f0c0fc00fe0c3fbf03e00308303e0ccf8f0fe
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 1319517357
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0033c303d0c00bf002000c4f031000c0000c3c03000f1
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 8999517357
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3313ccc40c31000c4f0313f0c4fc0c00c30f00c000c0000c03030f30c
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3e0033ff0c2fcc0830c20c0f83c02ff00830020c0f43c3dfc0083302
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 10279517357
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0c4fc313ccc4fc0c000c00c303c030f30c
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffc308303e0f0f803020f0f7f002ff00bf302
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 15399517357
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff0020c0f800f1000c0f00c3c0c4303d
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 16679517357
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff0020c0f800f1000c0f00c3c0c4303d
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 20519517357
noncomputable def c283tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc3f0300f0c3fc30f00c000c003f0000300c0c
noncomputable def c283tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3d003c40ff10c0f40f313c0c40c313f0c4ff31
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c283tll c283tlr
noncomputable def c283trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c2ff0083f02ffc0bf0023cff4fffd0c0083c02
noncomputable def c283trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fff800ff0cffc3c3e0ff0bffc20c0f833fe
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259010) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fcc00), (unpackWindows 3 3 2 0xf0c0), c283t⟩
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tll.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tlr.values = true := by
  decide +kernel
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trl.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283trr.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259010) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 23079517357
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303d3c0f40cf13cfc4fff1fc030f031000c00f303c03000f1
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00200f083ffd3fff7fffd0cff4f3fd0c3f4f0fdfc3f7f3fd
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffeffffbf3fe03ff83ffe00ff833fe0c0f83f3efc3f8f3fe
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffffffffff3ff03ffc3fff00ffc33ff0c3fcf0fffc3fcf3ff
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 39365377
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc0200f8c3e30c7c3100c0c0cf0300f1
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 1319365397
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0fbc0230f800f33c7c3103c4c0c00c3030f033cf1
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 2983365397
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30030c03c303ecc00bf0020000cc0313c0c4c00c000c0000c3c03000f1
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 3111365397
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c0310c0c4f0310c030f00c000c0000c300300031
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c00030c00c000ffc008003e0c00b30023c008303e
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 3879389397
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf103370f1f0c40f133c4c0cf030c3000c3030f0c0c31
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c00f30fbc3ec03fc0200f80023337ccdc00b03e
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 3879397397
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c40cd03c70f133c4c0cf030c3000c3030f0c3c31
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc3e003f00fc00bc023337ccd0008c3e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 3879413397
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1520000a0400000032812a660c2bfc000280caff0000bfa2bfc0a99ff0aff04cd200619700007dcafc00152afd19700548006614000000006000002bee180000aafbb491334abf865c
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x54e15f74d2a4a0000c08054d15f9b94cd2afe2ea4054995f9b90153857e6e4054abeeba94cd2afd2ea4000515f7150000e57ca04000195f7154cd2001aea53348018ba9
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 131871361) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x269be15fc529a6e000318a69b995fc522a6f457e8e8a9be15fa3a9a6f457f14933e00185324cf8afe14c805e0006532000aafb923a69b8000c1a0178afd14c8a9b995fa3a
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa99830ce272a67fc3389c00280cce272a67fc293f80007dda817000bfa3389c002fdca4fe2a67fa293f80082bee56a9a6f457f18a69be15fc622a6603293f8a99830a4fe
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2653108436066) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x30afd15f32beafe000c2bf457ddfc281857e8afb9403280030000), (unpackWindows 5 3 5 0x15334cd202a40028000), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 131871361) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2653108436066) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 3879429397
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0334ccd33c7f3103c7cf1fc33c0c3c33c3000c0c303033c31
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ffcf833e3cf800f30fbf02f308302c00bc02cc0bc3e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 3879453397
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7c3103c4c0c00c0c30f0c3c0c
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc02f3f4002c008c3e
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 3879461397
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4c0c00c0c30f0c3c0c
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f800f303f00233f7cfd000bc02
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 3879469397
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f103f4c0c00c0c30f0c3c0c
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc3e000b002f00bc3e
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 3879477397
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f7c3103c4c0c00c0c30f0c3c0c
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303fc02f3f4002c008c3e
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 3879501397
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd0fc7c3d03f7c0cf0c7c3000c0c3030300f1
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ccfe3ff800fc00bc023ff7ffd0008c3e
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 3879509397
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4f0cfc33c310cc0c0c00c0c30f0c3c0c
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff7f3df3c7ff1f0f40fd
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83c2ff08c3ecc0bf02c00bc020c0bcc2
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffff800f303c3fefcf8cfef3f8ffe
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 5351365397
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c30303033c31
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f003f00f303c003f008c3ef0fb003
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 5607365397
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303c003f008c3ec00c0f130c7c31f0300300030c0c00c4c02
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 5671365397
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f000fc0230fb003000bc3103c4c0c00c000cf030c02
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 6247365397
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00ccc3ef0fb033f3c40f133c7c0c00c0c0cf0c7c02
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 6311365397
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c02fc080f1f0c7f31f3c430c3c30c0c00c0330f033f0c
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f333c0cc333003cf3efcf8c3e330bcc2f0f8033
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 7783365397
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8003003fc3103c4c0c00c000cf033c02
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 7847365397
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000fc0230f800f03c4031f0c4c0c00c000cf030c02
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 7911365397
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c003f008c3e003fc3103c4c0c00c000cf030002
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 7975365397
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8003003fc3103c4c0c00c000cf033c02
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 8103365397
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8003003fc3103c4c0c00c000cf033c02
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 8167365397
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000fc0230f800f03c4031f0c4c0c00c000cf030c02
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 8231365397
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c003f008c3e003fc3103c4c0c00c000cf030002
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 8295365397
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8003003fc3103c4c0c00c000cf033c02
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 8487365397
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c033f008c3e003cc31f0c4c0c00c000cf0300f1
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 8551365397
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c033f008c3e003fc3103c4c0c00c000cf030c02
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 8615365397
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0cc03330cc00ff00bc3103c4c0c00c000cf030c3e
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 8807365397
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8033003fc3103c4c0c00c000cf033c02
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 8871365397
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f3c7f0cf0c7f313033c0c00c03300030f0c
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03ff3e00cc00f30fbc3efc080c2f308f3e
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 8935365397
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f0fcc03303cc00ff00bc3103c4c0c00c000cf030c3e
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 8999373397
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff0020c0f800f1000c0f00c3c0c4000d
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 8999389397
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0000bf0020c0f800f1000c0f00c3c0c4000d
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 2) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 8999413397
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff0020c0f800f1000c0f00c3c0c4000d
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 8999429397
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f0000bf0020c0f800f1000c0f00c3c0c4000d
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 8999501397
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03ff0020c0f800f1000c0f00c3c0c4003d
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 8999509397
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f4f03d3c3c40cf1000f4f031fc0c4f00c000c00330fc03000f1
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03ff00f3c3fbf0fe0c03c333e003f8303efc00800c2fc0f830fe
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 2) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 10279365397
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0f803e30f800f000bc3103c7c0c00c0c0c30c7c02
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 11751365397
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8003003c0f1000bc0c00c0c0cf0c7c02
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 11943365397
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e000c00ff0c40f100c0c0cf033c02
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 12007365397
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000fc0230f800f03c4031f0c4c0c00c000cf030c02
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 12071365397
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30f8003003c0f1000bc0c00c0c0cf0c7c02
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 12647365397
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e00cc00ff0c40f100c0c0cf033c02
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 12711365397
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f00bc31fcc40f1f030f0c00c03303033f0c
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0ff0f8f3e030bcc230fbf3e
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 14119389397
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337c3103c70f13033c0c00c0c30f0c0c31
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3f00fb03e3337ccdf008c3e
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 14119397397
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf0c40f1c3c4c0c00c0c30f0c3c0c
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30fcc3e3337ccdf00803f
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 14119429397
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf1fcc7f0cf0c40f1f033f303033c3000c0c303cc0f0c
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ffcf833e3cf803f30fbf02f30bc023337ccd0c0bc3e
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 14119453397
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff008cfdf3f4c3e03c7c0cf0c7c3000c0c3030300fd
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 14119461397
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7c3103c4c0c00c0c30f0c3c0c
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30ffc0203f4cfdf3f4c3e
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 14119469397
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc3ef3f7c02f0f80fdf0c40f1303003030c3c30f030cfd
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 14119477397
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff008cfdf3f4c3e03c7c0cf0c7c3000c0c3030300fd
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 14119501397
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f40f10fc7c3d3033c0c00c0c30f0c3c31
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcffe00fcc3ff008c3e0ff4ffdfff4cfe
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 14119509397
noncomputable def c339tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cfcc0c0cf03033000c0c30f0c0f30
noncomputable def c339tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f7f3d03f7cf1f0c7f3103c7ff1
noncomputable def c339tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c339tll c339tlr
noncomputable def c339trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0f0bfc230fbf023ff7ffdf00bcc2
noncomputable def c339trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffff803f30fc3fefcf8cfef3f8ffe
noncomputable def c339tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c339trl c339trr
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c339t⟩
theorem c339tll_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tll.values = true := by
  decide +kernel
theorem c339tlr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tlr.values = true := by
  decide +kernel
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c339tll c339tlr (by decide +kernel) c339tll_closed c339tlr_closed
theorem c339trl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trl.values = true := by
  decide +kernel
theorem c339trr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339trr.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c339trl c339trr (by decide +kernel) c339trl_closed c339trr_closed
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 15399365397
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0230f803f30c7c3100c0c0cf0300f1
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 16871365397
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f000fc0230f803f000bc3103c4c0c00c000cf030c02
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 17063365397
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc003f008c3e00ffc3103c4c0c00c000cf030c02
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 17127365397
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f000fc0230f803f03c4031f0c4c0c00c000cf030c02
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 17191365397
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f000fc0230f803f000bc3103c4c0c00c000cf030c02
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 17767365397
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc033f008c3e00ffc3103c4c0c00c000cf030c02
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 17831365397
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4c02f0c7f3103c7c0c3c3000c00c03303033f0c
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ffcf803300fcc3ef0f80c23c0bf02f308f3e
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 17895365397
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f03ccc3e00cc3f3300bc3103c4c0c00c000cf033c02
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 18343365397
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff00c003300c03ff00bc3103c4c0c00c000cf030c3e
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 18471365397
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f300cc3ef0fbc03f00bc3103c7c0c00c0c0c30c403e
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 20647365397
noncomputable def c350t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ffc008303e00c0cf031000c0f00c0033000f1
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c350t⟩
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  decide +kernel
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
