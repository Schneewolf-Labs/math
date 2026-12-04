import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def c1072M : Machine 4 := unpackMachine4 8463433217
noncomputable def c1072tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c10c00400c1c030430f0000c0c030f00c330f0
noncomputable def c1072tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f37f3c100f3733c13c307f0c10cf04f3c1
noncomputable def c1072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1072tll c1072tlr
noncomputable def c1072trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300333033bc0ce000ccc00ef0f34c0320003bc00e
noncomputable def c1072trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc003cff33ffccc3f33c3ccccf33f3ccf3f33
noncomputable def c1072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1072trl c1072trr
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1072t⟩
theorem c1072tll_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tll.values = true := by
  decide +kernel
theorem c1072tlr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tlr.values = true := by
  decide +kernel
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1072tll c1072tlr (by decide +kernel) c1072tll_closed c1072tlr_closed
theorem c1072trl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072trl.values = true := by
  decide +kernel
theorem c1072trr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072trr.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1072trl c1072trr (by decide +kernel) c1072trl_closed c1072trr_closed
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 11023433217
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccf000f00038c0ce000cc33c100f343001000c030f000304c032
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 14863433217
noncomputable def c1074tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c10030700c10c30730f0000c030300c3c03001
noncomputable def c1074tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cd00f3703cd30f3400cdccf04f3c1fcf0700cd
noncomputable def c1074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1074tll c1074tlr
noncomputable def c1074trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc333c00cc0333c0ccfc0ce00038c00e303380033
noncomputable def c1074trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003fcfcccff33ffccfcf3303ccf0f3333ccc3f33
noncomputable def c1074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246579) c1074trl c1074trr
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1074t⟩
theorem c1074tll_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tll.values = true := by
  decide +kernel
theorem c1074tlr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tlr.values = true := by
  decide +kernel
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1074tll c1074tlr (by decide +kernel) c1074tll_closed c1074tlr_closed
theorem c1074trl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074trl.values = true := by
  decide +kernel
theorem c1074trr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074trr.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246579) c1074trl c1074trr (by decide +kernel) c1074trl_closed c1074trr_closed
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 21263433217
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33c00fcc0ce300c8000e000cc00c10cf0430f0000c0c0f00c00403cd
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 23823433217
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8c0f20ff0403cd03f3430010030433f0000c030f00ffc033c1
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ffc3ffc0f33c00ff00ff30f38cfce33fc8000e303380033
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 783449237
noncomputable def c1077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x380330ff73fdc0c8c01030700c00c0cf033330c1
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1077t⟩
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  decide +kernel
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 783449277
noncomputable def c1078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038033cff703200380c1c304ccc00c0cf030043fd
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1078t⟩
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  decide +kernel
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 783449337
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32010000ab6e8448c48000201011803aadd22ec00eab74761200008048ce800754c763a001d531d848007990000000006008c480079900008755b6c19171d56de0
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14600ea8db8d1803aa36c0460000483002875599b991a1d5666e8bb0000120f09200003820008000183a8c8aadba398bb003cfa968c8800772962480000e099170000c1e
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18791480997) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3aac03a80038000), (unpackWindows 12 3 5 0x8bb0c8d000a5191645d1a30146008c761246240020000), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18791480997) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 783449357
noncomputable def c1080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3fdc0c800e30040c100c0cf0333033d
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  decide +kernel
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 783449377
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40c1c304c3df030ccc00c3c3033c0c01
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cc38033c0ccc0ecff7032003830e
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 783449437
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004cfcf3f3cf000c3c3033c3c3c
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0320038ffd33f7cfd0ff7ffd
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 783449457
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0133f3cfc3007cf000c3c3033c3c3c
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fff703200383fdf0f4cfdf3f4ffd
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 783449477
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c010304cfc00c0cf0f3c3cfc
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc0e00cf032cff4ffdfff400e
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 783449557
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330ff70320038c0100c0cf033f00c1
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 783457217
noncomputable def c1086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c0c800e3ff7cfd0ff7ffdf0f7c010307cf000c0cf03004cfd
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1086t⟩
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  decide +kernel
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 2063465217
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf00fc0c800e333b0c10ff4c0100c0cf003073fd
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 3343465217
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c13f040c1c3043c133c000100c00f0c3c0c01
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccce00cc00f00380cecff4032c0cb0ce
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 4623465217
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c133c0c0100c00f0c3c00c1
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ccce00cc00f00380cecff4032c0cb0ce
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 5903465217
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf00fc0c800e333b0c10ff4c0100c0cf003073fd
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 8463465217
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f4c0100c0c3033c00c1
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033c0ccc0ecff70320038cce
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 9743465217
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c00e333803303043fd00c0cf03007032
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 12303465217
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40c10ff4c0100c0cf0f3c3c01
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cc33f0cfccec0c800e3338033
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 14863465217
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f4c0100c0c3033c00c1
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc033c0ccc0ecff70320038cce
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 16143465217
noncomputable def c1095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf03fc0c800e333b0c10ff4c0100c0cf003073fd
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1095t⟩
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  decide +kernel
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 18703465217
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03070c10ff4c0100c0cf0f3c3c01
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc03330ccccefff7032003bcce
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 21263465217
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc00e333803303043fd00c0cf03007032
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 22543465217
noncomputable def c1098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf03fc03b0320038cce0ff70c13304c0100c0cf003073fd
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1098t⟩
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  decide +kernel
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 11023473217
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd30f43fdcff7c010307cf000c0cf030070c1
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc3303cf0f33c3bf0e003830ecc38033
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 17423473217
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70c10ff4c0100c0cf0f3c00c1
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03333ffc0efff70320038033
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 23823473217
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20f043fdc0c8c0100c0cf00fc00c1
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc03300380ce0f3803f
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 3343489217
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c10f0403d0fc000100c00f033c0c01
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf00cc00f033c0ce00cb03200383ce
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 4623489217
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c10f043f000c00f033c0c01
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3cec0c800e0338033
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 5903489217
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf0f3800e03380330ff40c10f043f000c0cf03007032
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 9743489217
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff430103043c10fc000100c00f033c0c01
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf00380cec0c80f20fc83ce
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 11023489217
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x52480000e08002000050e0000dcd5c4400042ed20100012bb480404500edca5229200008040021db9aa80000d85dae00004257690000000006008a480076900001295da400000003201
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x454a5295f039403b619c045361295f0114000120c0451db095f0115094a57c00242575360009295d4d80024a52baa0008d84aea80024252baa0008d85d4d80071db9556
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1910180778) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x76e652bc2576c2f294a12936123b6003b40038000), (unpackWindows 5 3 5 0xe011445240020000), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1910180778) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 12303489217
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fdcf04cc10f04fc10304ff030043f000c0cf0cfc30c1
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3f333c0cc333003c3cecf380ce003b00ec338033
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 1) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 21263489217
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3ce00380ce00cc3fd03043c10fc003003c0cf03007032
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 22543489217
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e03380330ff40c10f043f000c0cf03007032
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 23823489217
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c83c10ff4c0100c0cf00fc00c1
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce0fc800e0338033
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 11023497217
noncomputable def c1111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3304f0103070c133c0ff000c00f0c3c0c01
noncomputable def c1111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfd0ff73fd3cf40fdcf04fc130f70fd
noncomputable def c1111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1111tll c1111tlr
noncomputable def c1111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33b00e0c3b30ec3cb3f2c0c8332ccc800e
noncomputable def c1111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf0ccc0f30f3b3ce00cc3f3
noncomputable def c1111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c1111trl c1111trr
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1111t⟩
theorem c1111tll_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tll.values = true := by
  decide +kernel
theorem c1111tlr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tlr.values = true := by
  decide +kernel
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1111tll c1111tlr (by decide +kernel) c1111tll_closed c1111tlr_closed
theorem c1111trl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111trl.values = true := by
  decide +kernel
theorem c1111trr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111trr.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c1111trl c1111trr (by decide +kernel) c1111trl_closed c1111trr_closed
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 17423497217
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff073fc103f070fc133f0730010030730f0000c030f00c00700c1
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ff30f380033300cc300e00f38c032c0ff4c3fd0003b03ce
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 23823497217
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c83c10ff4c0100c0cf00fc00c1
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce0fc800e0338033
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 3343505217
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd0ff40c10f0403d0fc000100c00f033c0c01
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf00380cec0c80f20fc83ce
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 4623505217
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203043c10ff43f000c00f033c0c01
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0fc800e0338033
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 5903505217
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3ce00380ce00cf0320f043fd300403033c03f003043f2
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 8463505217
noncomputable def c1117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0320cff43ffd0c3f40fc10c0f403fd003040ff00c0040f30000c003300c3c00cc1
noncomputable def c1117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c0fcf0003c03f303fcc00cf000cc03ce03f380f0e00038030e0033800f3
noncomputable def c1117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1117tl c1117tr
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1117t⟩
theorem c1117tl_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tl.values = true := by
  decide +kernel
theorem c1117tr_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117tr.values = true := by
  decide +kernel
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 2) c1117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1117tl c1117tr (by decide +kernel) c1117tl_closed c1117tr_closed
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 9743505217
noncomputable def c1118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff430103043c10fc000100c00f033c0c01
noncomputable def c1118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf00380cec0c80f20fc83ce
noncomputable def c1118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1118tl c1118tr
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118tl_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tl.values = true := by
  decide +kernel
theorem c1118tr_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118tr.values = true := by
  decide +kernel
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1118tl c1118tr (by decide +kernel) c1118tl_closed c1118tr_closed
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 11023505217
noncomputable def c1119tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff033fc033f0333c03cf003fc030f0033c300f0000c000f0303c30cf0
noncomputable def c1119tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f0433c10f30403c1c0f0400c1c030433010c0043c010fc0430c1
noncomputable def c1119tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1119tlll c1119tllr
noncomputable def c1119tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd03ff403fd0c3f43cfdc0ff43c3d0ccf43fc1c3f04cfc10c0f43f3d
noncomputable def c1119tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccb0f3200ccb033230cc80c32c30cb00320fff40032300c8cc32
noncomputable def c1119tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c1119tlrl c1119tlrr
noncomputable def c1119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1119tll c1119tlr
noncomputable def c1119trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0e00338cc0e300380c0e30c3b0ff233fc8c3f2303c8ccf203fc8000e
noncomputable def c1119trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf003303f3b0fce33f3803cec0f3b0cce303380cce33338c3ce
noncomputable def c1119trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1119trll c1119trlr
noncomputable def c1119trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc003c0c0fc0fcf0ff30003f0f33c03cf0333c30cc033303ccf0cf3
noncomputable def c1119trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3f0fcfc333c03cfc0f3c00cfc033c0f0f00c3f030fc3c3c0ccf
noncomputable def c1119trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199695) c1119trrl c1119trrr
noncomputable def c1119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c1119trl c1119trr
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xccc00), c1119t⟩
theorem c1119tlll_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tlll.values = true := by
  decide +kernel
theorem c1119tllr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tllr.values = true := by
  decide +kernel
theorem c1119tll_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1119tlll c1119tllr (by decide +kernel) c1119tlll_closed c1119tllr_closed
theorem c1119tlrl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tlrl.values = true := by
  decide +kernel
theorem c1119tlrr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tlrr.values = true := by
  decide +kernel
theorem c1119tlr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c1119tlrl c1119tlrr (by decide +kernel) c1119tlrl_closed c1119tlrr_closed
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1119tll c1119tlr (by decide +kernel) c1119tll_closed c1119tlr_closed
theorem c1119trll_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119trll.values = true := by
  decide +kernel
theorem c1119trlr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119trlr.values = true := by
  decide +kernel
theorem c1119trl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1119trll c1119trlr (by decide +kernel) c1119trll_closed c1119trlr_closed
theorem c1119trrl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119trrl.values = true := by
  decide +kernel
theorem c1119trrr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119trrr.values = true := by
  decide +kernel
theorem c1119trr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199695) c1119trrl c1119trrr (by decide +kernel) c1119trrl_closed c1119trrr_closed
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c1119trl c1119trr (by decide +kernel) c1119trl_closed c1119trr_closed
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 16143505217
noncomputable def c1120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f04c3d33f4c0100c0cf00fc00c1
noncomputable def c1120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00cc03f03fc0cec0c83f200383ce
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1120t⟩
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tl.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120tr.values = true := by
  decide +kernel
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 18703505217
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x269200003820008000143a2d980efba500017abc80404500efba552480000e088a480002016cd20000805b348007790000000006008a480077900000fbd5e400000003201
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22a603be37e2dc00ef8df54e2001dafdb8880076bf011477de75e2d980004839c5a000267f1169df7c4e0008fbd54fa7169df7c4e0114000120f116800099f
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 568294058) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1df77dea03bc0038000), (unpackWindows 12 3 5 0x8b7116cc8a9b71154e388b6716808a6cd245240020000), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 568294058) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 21263505217
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c10f043f000c00f033c0c01
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce0fc800e0338033
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 22543505217
noncomputable def c1123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3ce00380ce00cf0320f043fd300403033c03f003043f2
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  decide +kernel
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 23823505217
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c83c10ff4c0100c0cf00fc00c1
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3ce0fc800e0338033
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 25103505217
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4c3d33f43fd30040c100c0cf00fc03c1
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f300fc0ff0f380330fc800e03380f3
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 8463513217
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd0330430fd00ff43001000c00f300c3c000c1
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0ff300f3c0033300c8000e03c3803f3
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 2) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 11023513217
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x149200003820008000143804500edca50001a78c8040004aad201012e03b63940006a55690229200008048a4800769000000000600000474f18000012955a400000003201
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x454752957000876c757c0454a52957000876e6eac045363a93f0115a94a55c0024a555360009a9554d80026a52aaa0000d8e9e480024a52aaa00091d4aaa80450000483
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 611644686) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8eb52aca558ea5a94a5291db18e9e03b40038000), (unpackWindows 4 3 5 0x11445240020000), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 2) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 611644686) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 17423513217
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf38000ecc03bf3fd0cff4f3fd300c8c3fd0030403fd0c00400300c3c330f0cc007c3fd
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffffcfffcffff03ffcc0fff03fc3fff3ffcc3ff3cffccc033fcf38003303fcffff3
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 2) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 21263513217
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03043c133f43f000c00f033c0c01
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcc03f03fc3cec0c800e0338033
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 23823513217
noncomputable def c1130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8cfd0ff4ffd30040c100c0cf00fc03c1
noncomputable def c1130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0fcc03f03fc3ce0fc800e0338033
noncomputable def c1130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1130tl c1130tr
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130tl_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tl.values = true := by
  decide +kernel
theorem c1130tr_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130tr.values = true := by
  decide +kernel
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1130tl c1130tr (by decide +kernel) c1130tl_closed c1130tr_closed
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 2063681237
noncomputable def c1131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0f38033030703200c000c3004cf2
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1131t⟩
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 1) c1131t.values = true := by
  decide +kernel
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 2063681257
noncomputable def c1132t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf00f38003303fc830f200fc8000e300c800c1000c80001000c0000c0c00400f2
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1132t⟩
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 2) c1132t.values = true := by
  decide +kernel
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 2063681277
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20304032c0c83cc00c000c0330c01
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c3ce0fc800e0338033
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 1) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 2063681297
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0f38033030703200c000c3004cf2
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 2063681337
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0f38033030703200c000c3004cf2
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 2063681357
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32300430103043cc00c000c0330001
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c033033c00e03c8cf20fc83ce
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 1) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 2063681377
noncomputable def c1137t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00cf0003803f203fc803ce003c80032300c83001000c0000c0030430f2
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1137t⟩
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137t.values = true := by
  decide +kernel
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 2063681397
noncomputable def c1138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0f38033030703200c000c3004cf2
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  decide +kernel
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 2063681457
noncomputable def c1139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0f38033030703200c003c3004cf2
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1139t⟩
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 1) c1139t.values = true := by
  decide +kernel
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 2063681477
noncomputable def c1140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c3ce00380ce00cf03230c8c0100c003c0304cf2
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1140t⟩
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  decide +kernel
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 2063681497
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2c30703233cbc0100c003c30040c1
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc33033ffce0f3b3ce3f38033
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 2063681537
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf0f3800e0338033c0c80c10f0403c00c00f03004cf2
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 2063681557
noncomputable def c1143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0f38033030703200c003c3004cf2
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1143t⟩
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 1) c1143t.values = true := by
  decide +kernel
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 2063681577
noncomputable def c1144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf00cc0cf0038cf20fc83cec0c8c0103040fc00c003c0ff00f2
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1144t⟩
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  decide +kernel
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 3343689217
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0f38033003703200c0c010304cf2
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 3343729217
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e0f38033003703200c0c010304cf2
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 3343809217
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd00c83c100f40fd0004c0100c00f00fc00c1
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c033003c0cf00380ce03c8cf20fc83ce
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 4623681217
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00383ce00cf03200c0c010304cf2
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 5903681217
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3ce00cc00fc0c8cf200c0c01030400e
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 8463689217
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33304300d0c3040cc1c33043001003040330000c0c030c0cc300c1
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30033f03ce000cf003300c3b030e0c3c8000e3003803ce
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 8463753217
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf003cc000f00f38000e00c380033300c80cc10c0343001000c003300030430f2
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 8463833217
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc00cf00f38000e00c380033300c80cc10c0f43001000c003300030430f2
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 2) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 12303681217
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0ccf333cf3b00e0f3803333c8cc1c0c80c100c0c01c30400e
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 14863681237
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf38033c038cf200383ce33040c1c304c0c00c30303007032
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 14863681277
noncomputable def c1155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e0f38033030703200c0c0c3004cf2
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  decide +kernel
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 14863681297
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303303ff3ce00383ce00cf0c1c0c8c0100c0c0c0304cf2
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 14863681337
noncomputable def c1157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303fccf200383ce30040c100c000c3033032
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1157t⟩
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  decide +kernel
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 14863681377
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e0f38033030703200c0c0c3004cf2
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 14863681457
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cb0c1c0cbc0100c0c3c30040c1
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03303fcfce00383cecf3bfce
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 14863681497
noncomputable def c1160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2c30703233cbc0100c0c3c30040c1
noncomputable def c1160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303fffce0f3b3ce3f38033
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1160t⟩
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tl.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160tr.values = true := by
  decide +kernel
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 14863681537
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33003fc000e300c830f200f38300100304303c000c003f0003f00fc1
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 14863681597
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e0f38033030703200c0c3c3004cf2
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 16143689217
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffcf38033c038cf200383ce30370c13304c0100c30300307032
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 17423681217
noncomputable def c1164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303303ff3ce30383ce00cf03233c80c100c0c01c30400e
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1164t⟩
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  decide +kernel
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 18703681217
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xec0c8cf2f3c80c100c0c01f0070c1
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fc033cf38fceff3bc33
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 21263681217
noncomputable def c1166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f3800e0338033c0c80c10f043f000c00f03004cf2
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1166t⟩
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  decide +kernel
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 22543681217
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff03383ce00cf03233c80c100c0c010f0400e
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 783889337
noncomputable def c1168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf032003803330040c100c000c3033c0d
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1168t⟩
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  decide +kernel
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 783889357
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf0320038033030400d00c0c0c3007c0d
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 783889377
noncomputable def c1170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0c800e00cc0c100c0c0c3007c0d
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1170t⟩
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  decide +kernel
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 783889437
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc100cf030010030430f0000c0f03003cc0303c
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc00330c3cc000e0c33403cd300c80f0e
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 2) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 783889557
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c34c0df0370c13c040c13304f3cc0f0c3c3cc00300cc333000f0c01
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff303cccf300cc30ecc38333003b332c3cbccd03370cdc0cb00e
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 14863913217
noncomputable def c1173tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0733c1c030430c1cc30730f00c004f030000c030300c3c000c1
noncomputable def c1173tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8000ec0f34c3cdf0f3430cdcc33400cdfcf04f00dc033403cd
noncomputable def c1173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c1173tll c1173tlr
noncomputable def c1173trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ccfcf33f0ccc0f33c3ccc0333c0ccc00333033bc0cec00ccc333
noncomputable def c1173trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cffc33fcc0fc033fc0cff30f3c00ffff33cfcccff330c3cc303f
noncomputable def c1173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c1173trl c1173trr
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1173t⟩
theorem c1173tll_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tll.values = true := by
  decide +kernel
theorem c1173tlr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tlr.values = true := by
  decide +kernel
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c1173tll c1173tlr (by decide +kernel) c1173tll_closed c1173tlr_closed
theorem c1173trl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trl.values = true := by
  decide +kernel
theorem c1173trr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trr.values = true := by
  decide +kernel
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c1173trl c1173trr (by decide +kernel) c1173trl_closed c1173trr_closed
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 783969337
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14998000b9da2660002e7400000032012292000080594480002010001ad660448a48017d4c6512005f531eca02fad240000000060004502fad2400097d6b2a14f65f5acd0
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x10502fa7eb7c140be9fac8a480079930114000120deca00004836512001e64d4f60000a5e00217d6959a8920000382829e005d9a54920000382000800014394f85f5a566
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244098758705) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xbeb40be800b8000), (unpackWindows 12 3 5 0x7b28a7c0008414f53d8f828105008a651245240020000), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 2) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244098758705) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 783969377
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f400c10c0f40ccc000c000cc0c3303001
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc00f30c3cc030e300c80332000380033
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 783969437
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc010ff0ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc03333cf032f0f4cfdf3f400e
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 8463985217
noncomputable def c1177tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc130f70c13c040c133073303cc0c3000c30300cc0c01
noncomputable def c1177tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f2fff7032ccc8cfdf3f40fd3cf7f3dc3f4ffd
noncomputable def c1177tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1177tll c1177tlr
noncomputable def c1177trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330ccf3ce33383ce3f3b30e033b00e3fc800e0c3b0ce
noncomputable def c1177trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33c00fc03f3f333cc3f33fcc30f
noncomputable def c1177tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1177trl c1177trr
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1177t⟩
theorem c1177tll_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tll.values = true := by
  decide +kernel
theorem c1177tlr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tlr.values = true := by
  decide +kernel
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1177tll c1177tlr (by decide +kernel) c1177tll_closed c1177tlr_closed
theorem c1177trl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177trl.values = true := by
  decide +kernel
theorem c1177trr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177trr.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1177trl c1177trr (by decide +kernel) c1177trl_closed c1177trr_closed
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 21263985217
noncomputable def c1178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7032f0f4cfd0ff4c010304cf000c00f00fc03c1
noncomputable def c1178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3f300ff03f0f3803300380ce3338cf3
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1178t⟩
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  decide +kernel
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 845809437
noncomputable def c1179tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3334cccd0033400c103304c0cd000f03330cccc33030000c0303000cc0c03c
noncomputable def c1179tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3333cc00f3000ccc033303cc030e0cc38300ecc008000ecc03b330e
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1179t⟩
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tl.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tr.values = true := by
  decide +kernel
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 845817437
noncomputable def c1180tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300f33330000f00330000c03030cc0c03330
noncomputable def c1180tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd033340cc10cc0733010030400cd
noncomputable def c1180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c1180tll c1180tlr
noncomputable def c1180trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc038000e0c0380cc2cc00800c230308ccc2
noncomputable def c1180trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc0f3033ccc0330cc3b330e000cc00f3
noncomputable def c1180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c1180trl c1180trr
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1180t⟩
theorem c1180tll_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tll.values = true := by
  decide +kernel
theorem c1180tlr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tlr.values = true := by
  decide +kernel
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c1180tll c1180tlr (by decide +kernel) c1180tll_closed c1180tlr_closed
theorem c1180trl_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180trl.values = true := by
  decide +kernel
theorem c1180trr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180trr.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c1180trl c1180trr (by decide +kernel) c1180trl_closed c1180trr_closed
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 2) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 845825437
noncomputable def c1181tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c03f300c3c03c30000c03030030c03330
noncomputable def c1181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333400c100334033c0ffc0003c030f00f3c
noncomputable def c1181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1181tll c1181tlr
noncomputable def c1181trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3080f020fc08030203f3430020f0083302
noncomputable def c1181trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc0c3300ccc0c0e0cf083fc2000380033
noncomputable def c1181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c1181trl c1181trr
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 1 3 2 0x0), c1181t⟩
theorem c1181tll_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tll.values = true := by
  decide +kernel
theorem c1181tlr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tlr.values = true := by
  decide +kernel
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1181tll c1181tlr (by decide +kernel) c1181tll_closed c1181tlr_closed
theorem c1181trl_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trl.values = true := by
  decide +kernel
theorem c1181trr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181trr.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c1181trl c1181trr (by decide +kernel) c1181trl_closed c1181trr_closed
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 2) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 845809457
noncomputable def c1182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf003cc0f333000c0c300cc0f30
noncomputable def c1182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080cdc3370c13004f010304cc1
noncomputable def c1182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1182tll c1182tlr
noncomputable def c1182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf33303cf0333c380330ccc30ec038c0e330b3023c0b0c2003b30e
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1182t⟩
theorem c1182tll_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tll.values = true := by
  decide +kernel
theorem c1182tlr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tlr.values = true := by
  decide +kernel
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1182tll c1182tlr (by decide +kernel) c1182tll_closed c1182tlr_closed
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  decide +kernel
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 845817457
noncomputable def c1183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf333000c0c300cc0f30
noncomputable def c1183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334cc103340c10c073013c070c1
noncomputable def c1183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1183tll c1183tlr
noncomputable def c1183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e330800ec0380c2300b3023c0b0c2
noncomputable def c1183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33303cf033cc38f0e00cc333
noncomputable def c1183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1183trl c1183trr
noncomputable def c1183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1183tl c1183tr
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1183t⟩
theorem c1183tll_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tll.values = true := by
  decide +kernel
theorem c1183tlr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tlr.values = true := by
  decide +kernel
theorem c1183tl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1183tll c1183tlr (by decide +kernel) c1183tll_closed c1183tlr_closed
theorem c1183trl_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183trl.values = true := by
  decide +kernel
theorem c1183trr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183trr.values = true := by
  decide +kernel
theorem c1183tr_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1183trl c1183trr (by decide +kernel) c1183trl_closed c1183trr_closed
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1183tl c1183tr (by decide +kernel) c1183tl_closed c1183tr_closed
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 845825457
noncomputable def c1184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf303c0cf0f3000c303030c003c
noncomputable def c1184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b0cdc008cc13c040c1c3040cd
noncomputable def c1184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1184tll c1184tlr
noncomputable def c1184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf33303cf0333c380330ccc30ec038c0e330b3023c0b0c2003b30e
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1184t⟩
theorem c1184tll_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tll.values = true := by
  decide +kernel
theorem c1184tlr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tlr.values = true := by
  decide +kernel
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1184tll c1184tlr (by decide +kernel) c1184tll_closed c1184tlr_closed
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  decide +kernel
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 845833457
noncomputable def c1185tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3033c30cf3c33c000f3003c000c03030cc0c0033c
noncomputable def c1185tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33730c13c307f0c10030700c13ccf3f33c0c00430c1
noncomputable def c1185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c1185tll c1185tlr
noncomputable def c1185trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30038f0c2fc308000e0c00830c230337c0cd3000b30c2
noncomputable def c1185trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccc3333cccccf333c0cccc333000cf003300ccfc333
noncomputable def c1185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c1185trl c1185trr
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1185t⟩
theorem c1185tll_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tll.values = true := by
  decide +kernel
theorem c1185tlr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tlr.values = true := by
  decide +kernel
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c1185tll c1185tlr (by decide +kernel) c1185tll_closed c1185tlr_closed
theorem c1185trl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185trl.values = true := by
  decide +kernel
theorem c1185trr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185trr.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c1185trl c1185trr (by decide +kernel) c1185trl_closed c1185trr_closed
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 2125761537
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f000f0c02
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 3405761537
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f300800e03380c10f0403c00c00f00004002
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 4685761537
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0200380ce03043c100c00f000f0002
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 5965761537
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f000f0c02
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 8525761537
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f000f0c02
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 9805761537
noncomputable def c1191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f300800e03380c10f0403c00c00f00004002
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1191t⟩
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  decide +kernel
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 11085761537
noncomputable def c1192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0200380ce03043c100c00f000f0002
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1192t⟩
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  decide +kernel
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 12365761537
noncomputable def c1193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e033803303043c100c00f000f0c02
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1193t⟩
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  decide +kernel
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 17485761537
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f000f0c02
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 18765761537
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0203043c13ff3cfc0ff3ffc03f0c3cf0f03f000c00f000f0cfc
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff00fcc33f0cc3ce00380ce00ccc3f
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 1) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 21325761537
noncomputable def c1196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f000f0c02
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1196t⟩
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  decide +kernel
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 22605761537
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e033803303043c100c00f000f0c02
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 845761577
noncomputable def c1198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3080cc2003083002cc00830c200304033c30cf0003c000c00330300f00cc1
noncomputable def c1198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3333cc00f3000ccc033303cc030e0cc38300ecf308000ecc03b330e
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1198t⟩
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tl.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198tr.values = true := by
  decide +kernel
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 2) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 845761597
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3c0cfc0e00cc0f3003b0c1300b03c00c003c0304c0e
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 2126049217
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380330f0403d00c00f00304c02
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 3406049217
noncomputable def c1201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f300800e03383c100f400100c00f00304002
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1201t⟩
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  decide +kernel
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 4686049217
noncomputable def c1202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f300800e03383c100f400100c00f00304002
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1202t⟩
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  decide +kernel
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 5966049217
noncomputable def c1203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380330f0403d00c00f00304c02
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1203t⟩
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  decide +kernel
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 8526049217
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380330f0403d00c00f00304c02
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 9806049217
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f300800e03383c100f400100c00f00304002
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 11086049217
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc00f300800e03383c100f400100c00f00304002
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 12366049217
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c00e03380330f0403d00c00f00304c02
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 16206049217
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f300800e03383c100f4c0100c00f00307002
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 17486049217
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f0403d00c00f00304c02
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 21326049217
noncomputable def c1210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f0403d00c00f00304c02
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1210t⟩
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  decide +kernel
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 22606049217
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f0403d00c00f00304c02
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 23886049217
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f030800e03383c100f430100c00f00304c02
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 846073217
noncomputable def c1213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c3cccf3c0cfc0e00cc0f3003b03d300b0c100c00c100f4c0e
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1213t⟩
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  decide +kernel
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 14926289217
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00b30020333400cd30334cccd003043330cccc33030000c0303000cc00cc1
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f300fc0cf3003ccc0f3333cf330e000cc030e0c03b300e0cc38c033
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 2) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 14926377217
noncomputable def c1215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e03380330f040fd00c0c300304c02
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1215t⟩
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  decide +kernel
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 14926393217
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3b0fd300b0c100c0c3003040fd
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffff300ff3f3f3380330fccff3
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 21326241217
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00380ce00cc3c100c00f00304c02
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 21326593217
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03043c13334cf000c3c3003c03f0
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03f03fc03300380ce0f3803f
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 846609257
noncomputable def c1219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3200380c100c3c300c30ccd
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  decide +kernel
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 846609277
noncomputable def c1220tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030c30c33300ccccc0300c00c33033030cc0f030000c3303000cc03330
noncomputable def c1220tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3340ccdcf304c0cd0c3370cc13330700c1ccc3000c1033043cc1
noncomputable def c1220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c1220tll c1220tlr
noncomputable def c1220trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ecc038ccf2033cb0cf20003800f2c03c8303233334c032cc0c8c0f2
noncomputable def c1220trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33ccccf3c03ccc0f3033cc0033300cc330ec0c38c30eccc3800f3
noncomputable def c1220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c1220trl c1220trr
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c1220t⟩
theorem c1220tll_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220tll.values = true := by
  decide +kernel
theorem c1220tlr_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220tlr.values = true := by
  decide +kernel
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c1220tll c1220tlr (by decide +kernel) c1220tll_closed c1220tlr_closed
theorem c1220trl_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220trl.values = true := by
  decide +kernel
theorem c1220trr_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220trr.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c1220trl c1220trr (by decide +kernel) c1220trl_closed c1220trr_closed
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 2) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 846609297
noncomputable def c1221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303303ccc0e30c800e00cc0c1c30430c00c3c30cc30ccd
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1221t⟩
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  decide +kernel
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 846609337
noncomputable def c1222tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff000030f0f03f3c0f3f03f0c0f330000c0f030030c0ff30
noncomputable def c1222tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc30f30c03c303f0c3f030030c3c0300c0c0f030330c
noncomputable def c1222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c1222tll c1222tlr
noncomputable def c1222trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c320ccc833cd0ff3430320030430cd3f330f3cc3ff303ccd
noncomputable def c1222trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc0033030cc03330ffc8000e0c3c83cf20cfc80c0e
noncomputable def c1222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1222trl c1222trr
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1222t⟩
theorem c1222tll_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tll.values = true := by
  decide +kernel
theorem c1222tlr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tlr.values = true := by
  decide +kernel
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c1222tll c1222tlr (by decide +kernel) c1222tll_closed c1222tlr_closed
theorem c1222trl_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222trl.values = true := by
  decide +kernel
theorem c1222trr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222trr.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1222trl c1222trr (by decide +kernel) c1222trl_closed c1222trr_closed
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part112
