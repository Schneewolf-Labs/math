import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1079M : Machine 4 := unpackMachine4 1987135297
noncomputable def c1079tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc3330c0c00c0c3000300cc
noncomputable def c1079tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80fdc3f40f1cf30fccff330f1
noncomputable def c1079tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1079tll c1079tlr
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cfc03c0cf0f3fff3cfccff3c0ccff2ffc80330fcc00f
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1079t⟩
theorem c1079tll_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tll.values = true := by
  decide +kernel
theorem c1079tlr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tlr.values = true := by
  decide +kernel
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1079tll c1079tlr (by decide +kernel) c1079tll_closed c1079tlr_closed
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 1987175297
noncomputable def c1080tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc52001ddaa00048065a1c4d2001ddaa1348000050c000000006020a48000180929200006020a9000050c
noncomputable def c1080tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b76ee8f314c5dbba3ced3176ee8f000c5dbba3c82a401ddaa31480077534ed2001dd4d134c5dbba3c
noncomputable def c1080tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4073776969384) c1080tlll c1080tllr
noncomputable def c1080tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1376edf4b1485dbb7aaed2176edea80000065382a7683bb77069050eeddc94d2176edeaa98a0eeddc102683bb770418a0eeddc1a414000ee9714eddbba3ced3b76ee8f000000032815494000ee941da0eeddc1
noncomputable def c1080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1326840527420) c1080tll c1080tlr
noncomputable def c1080trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa414000120f14eddbb7d2ed3b76edf4800eddbb7d24d3176edf4b14c5dbb7d2ed3176edf4934eddbb7d2
noncomputable def c1080trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa768ddbfb0e98a376fec30768ddbfb0c09a376fec30000329d20c09a00038170000ddbf09c18a376fec3
noncomputable def c1080trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453041124483) c1080trll c1080trlr
noncomputable def c1080trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa768ddbf1de98a376fc770768ddbf1dc09a376fc77a7683bb61bc000376fc770628ddbf1de98a0eed86fa768ddbfb8c18a0eed86fa628ddbfb8c000376fee30268ddbfb8c18a376fee30768ddbfb8c1da0eed86f
noncomputable def c1080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2818840738143) c1080trl c1080trr
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3319510994) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2edd80771dda01940018000), (unpackWindows 21 3 5 0x769dc53a9a7400ef698c5309a6000c53b407694c5018a013482a5da431482690549548280048000), c1080t⟩
theorem c1080tlll_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tlll.values = true := by
  decide +kernel
theorem c1080tllr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tllr.values = true := by
  decide +kernel
theorem c1080tll_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4073776969384) c1080tlll c1080tllr (by decide +kernel) c1080tlll_closed c1080tllr_closed
theorem c1080tlr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tlr.values = true := by
  decide +kernel
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1326840527420) c1080tll c1080tlr (by decide +kernel) c1080tll_closed c1080tlr_closed
theorem c1080trll_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trll.values = true := by
  decide +kernel
theorem c1080trlr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trlr.values = true := by
  decide +kernel
theorem c1080trl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453041124483) c1080trll c1080trlr (by decide +kernel) c1080trll_closed c1080trlr_closed
theorem c1080trr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trr.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2818840738143) c1080trl c1080trr (by decide +kernel) c1080trl_closed c1080trr_closed
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3319510994) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 1987183297
noncomputable def c1081tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3300cc00f33000c000c030300003000cc
noncomputable def c1081tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f300fccc3f30f3ccf0f3033ccccf33f3cc
noncomputable def c1081tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1081tlll c1081tllr
noncomputable def c1081tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0fcb03f230fcb00fdf0fc400fd00fcb03f1c03c403f1fff303fcccff30ffcc003c4c3f1
noncomputable def c1081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249804) c1081tll c1081tlr
noncomputable def c1081trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcc00333ffcbfff20ffcb0ff233fcbcff2cffc80ff3
noncomputable def c1081trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3f3fcf3ff3fcfcfc3f3ccfcf0ff3fc3cfc0f3cc3cff033c00cfc033cc0cf00f3c0fcf
noncomputable def c1081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1081trl c1081trr
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1081t⟩
theorem c1081tlll_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tlll.values = true := by
  decide +kernel
theorem c1081tllr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tllr.values = true := by
  decide +kernel
theorem c1081tll_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1081tlll c1081tllr (by decide +kernel) c1081tlll_closed c1081tllr_closed
theorem c1081tlr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tlr.values = true := by
  decide +kernel
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249804) c1081tll c1081tlr (by decide +kernel) c1081tll_closed c1081tlr_closed
theorem c1081trl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trl.values = true := by
  decide +kernel
theorem c1081trr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trr.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1081trl c1081trr (by decide +kernel) c1081trl_closed c1081trr_closed
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 1987191297
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc80fdc3f40f13f33fccc3c43cc3333ccc033003030c000cc3333cc
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33f00f033c3cfffcf3f33fcc0333fcbff20fcc00f
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 1987199297
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc80fdc3f40f13f33fccc3c43cc3333ccc033003030c000cc3333cc
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33f00f033c3cfffcf3f33fcc0333fcbff20fcc00f
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 3267055297
noncomputable def c1084tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c0c300030ccc
noncomputable def c1084tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83cdcf340cd03c70f100370cd
noncomputable def c1084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1084tll c1084tlr
noncomputable def c1084trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcfff20fcb3f23fc8033
noncomputable def c1084trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf003f00f033c3cf
noncomputable def c1084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1084trl c1084trr
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1084t⟩
theorem c1084tll_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tll.values = true := by
  decide +kernel
theorem c1084tlr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tlr.values = true := by
  decide +kernel
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1084tll c1084tlr (by decide +kernel) c1084tll_closed c1084tlr_closed
theorem c1084trl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084trl.values = true := by
  decide +kernel
theorem c1084trr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084trr.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1084trl c1084trr (by decide +kernel) c1084trl_closed c1084trr_closed
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 3267111297
noncomputable def c1085tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x331ff30031f333f0c3330fccf030ff03030f3000c0c3033c0f0c
noncomputable def c1085tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3200c83cdcf37032033430dcc3400dc3c43f1c0370cd
noncomputable def c1085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1085tll c1085tlr
noncomputable def c1085trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cccf3cccfff2c0cc0f3cfcb0f20fcbf32ccc8f3203c8ff2
noncomputable def c1085trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3cccff33f3cf033f00fcc3cff30fcf3f3ffcf0cf
noncomputable def c1085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1085trl c1085trr
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1085t⟩
theorem c1085tll_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tll.values = true := by
  decide +kernel
theorem c1085tlr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tlr.values = true := by
  decide +kernel
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1085tll c1085tlr (by decide +kernel) c1085tll_closed c1085tlr_closed
theorem c1085trl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085trl.values = true := by
  decide +kernel
theorem c1085trr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085trr.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1085trl c1085trr (by decide +kernel) c1085trl_closed c1085trr_closed
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 3267151297
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f230fc83032000f7003d00fcbf3cc003c733cc000c033cc3cf3300f1
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cffffcc00cfc033c3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 3267183297
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fd00ff40ff133fc7003d003c4c0f1000c033cc0ff30c3f1
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3c0ff33033cc3cf0cfc80ff203ff70ffd00fc83ff2
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 3267191297
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff40f2c3f403d03f43fd03c7fcc00c7ccc00c0ccc3f330f1
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3f00fc33f3cf3fcc3f3cfccff20fcb3f2ffcbff3
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 4550247297
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2f0fcb00f100fcb03f23cf33f3cc000c033ccccf3000f1
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cfff3fffccc0cff3fcc3ff303fcf0ff333fcf3ff3
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 4566247297
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3333c0ff33033f0f0ec003b0c0e00f380cf1003c430f103cc00030300c0cc300cf3003f2
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 4588647297
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f2000fb03f20c0c803f230fcbf3cc003c733cc000c033cc3cf3300f1
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cffffcc00cfc033c3ff3cffcccff303fcf0ff3f3fccfff3
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 2) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 4598247297
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10ffc43fcc003c433f103fc0cff0000c0c0f030fc033cc
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c0ff33033cc3cfc0ff80ffe03fcb003ec03fb0ffe
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 4601447297
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f203fc80ff133fc403f2003c4c0f1000c033cc0ff30c3f1
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf33f3c0ff33033cc3cfc0ff80ffec00fb00fe00ffb0ffe
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 5827095297
noncomputable def c1094tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1529568f68f280002400c55871529500368f2848c5400da3ca1529500000a0c0000000000c0152890000030048c2400000c01231500000a0c
noncomputable def c1094tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x48c5400da28f1c61268f69f3054a5400da28f0959268f69f302564800da7cc2559200369f307184800da7cc2559268f69f30
noncomputable def c1094tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 320049838985000) c1094tlll c1094tllr
noncomputable def c1094tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x9560da7e1495923000036895848c0000da2500958369f8524a54a0000da2548c55a3da28f0002569f8568c0000000031404c54a0000da25
noncomputable def c1094tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x29528f68f6955648c0da3da5561230368f6954a54a0da3da5500958f69f852409563da7e14901c60f69f8524c54a0da3da55
noncomputable def c1094tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7799889715529) c1094tlrl c1094tlrr
noncomputable def c1094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 372276641303100) c1094tll c1094tlr
noncomputable def c1094trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1648c0000090300071a7e18d88a54a00000903315280000240c000969f8515a59230f68f6955848c3da3da550000000c51c08002569f8515a
noncomputable def c1094trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x61230000355acc54a0000d56b59230000355ac001c69f85847256480000303c02560000d21700001f851709ca54a0000d56b
noncomputable def c1094trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 206686467) c1094trll c1094trlr
noncomputable def c1094trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1f86395cd648c3da3d56b61230f68f55aca54a3da3d56b31528368f55ad648c0da3d56b61230368f55acc54a3da3d56b
noncomputable def c1094trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1f851725c09563da7d28701c60f69f4a1c09560da7d2877184800da31fe559268f68c7f71849a3da31fc07180da7d287
noncomputable def c1094trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 657035510582399) c1094trrl c1094trrr
noncomputable def c1094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 181737475003755) c1094trl c1094trr
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 216922652400213) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x69f84f69f0da7da3da00368f68f0da3c00c50000c0000), (unpackWindows 16 3 6 0x94001c01c60095600959231554a55c61295648959261231648c31528a54a000240000), c1094t⟩
theorem c1094tlll_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlll.values = true := by
  decide +kernel
theorem c1094tllr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tllr.values = true := by
  decide +kernel
theorem c1094tll_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 320049838985000) c1094tlll c1094tllr (by decide +kernel) c1094tlll_closed c1094tllr_closed
theorem c1094tlrl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlrl.values = true := by
  decide +kernel
theorem c1094tlrr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlrr.values = true := by
  decide +kernel
theorem c1094tlr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7799889715529) c1094tlrl c1094tlrr (by decide +kernel) c1094tlrl_closed c1094tlrr_closed
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 372276641303100) c1094tll c1094tlr (by decide +kernel) c1094tll_closed c1094tlr_closed
theorem c1094trll_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trll.values = true := by
  decide +kernel
theorem c1094trlr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trlr.values = true := by
  decide +kernel
theorem c1094trl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 206686467) c1094trll c1094trlr (by decide +kernel) c1094trll_closed c1094trlr_closed
theorem c1094trrl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trrl.values = true := by
  decide +kernel
theorem c1094trrr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trrr.values = true := by
  decide +kernel
theorem c1094trr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 657035510582399) c1094trrl c1094trrr (by decide +kernel) c1094trrl_closed c1094trrr_closed
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 181737475003755) c1094trl c1094trr (by decide +kernel) c1094trl_closed c1094trr_closed
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 216922652400213) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 5827111297
noncomputable def c1095tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330fcc3c33f0c3330ff03030f3000c0c3033c3c0c
noncomputable def c1095tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2ccc8f32fcc83cdcf340cd03c70f1c334332
noncomputable def c1095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1095tll c1095tlr
noncomputable def c1095trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff333cfcf30fcf33303cf033ffc80330ccf0f3
noncomputable def c1095trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c30f003f00fcc3cccf
noncomputable def c1095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1095trl c1095trr
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1095t⟩
theorem c1095tll_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tll.values = true := by
  decide +kernel
theorem c1095tlr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tlr.values = true := by
  decide +kernel
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1095tll c1095tlr (by decide +kernel) c1095tll_closed c1095tlr_closed
theorem c1095trl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trl.values = true := by
  decide +kernel
theorem c1095trr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095trr.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1095trl c1095trr (by decide +kernel) c1095trl_closed c1095trr_closed
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 5827175297
noncomputable def c1096tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2528576dd49f1850e0035db2838a4000d76ca000215db7527c0002400c54870948e0035db280000000000c00e2890000030040a2400000c02148e0035db28
noncomputable def c1096tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x148520d76dd390094835db74e408520d76dd394a14835db74e5438a0000d7256148576dd49f000000000c50148e2800035c94a40a0000d725
noncomputable def c1096tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 585633248006780) c1096tlll c1096tllr
noncomputable def c1096tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x8576dd352a148e5db75f2a6143976dd7ca800095db74d4a50e2835db75040000003147024985035db74e546140d76dd3948e2835db7504948e5db75f2a
noncomputable def c1096tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc51c9036146176dd7d49238a00000903290280000240c94985db75f528528576dd352985215db74d4a0006176dd7d4a14985db75f52
noncomputable def c1096tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 163420782939466) c1096tlrl c1096tlrr
noncomputable def c1096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6683195006265) c1096tll c1096tlr
noncomputable def c1096trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4a149b75f84ed85185db7543700949b75f84ec08526dd7e13b0006176dd50dc94985db7543738a400000283c02520000ce1700001b74d609e14985db75437
noncomputable def c1096trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x128526dd7e16300001b75f858c02526dd7e16302149b75f858d238a0000d05f01851b75f84ed26146dd7e13b51851b75f84ed438a0000d05f
noncomputable def c1096trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 360993844093243) c1096trll c1096trlr
noncomputable def c1096trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x6140d76ce770214835db39dd28520d76ce775214835db39de148e0035ca6f01851b75f858d26146dd7e16351851b75f858d850e0035ca6f
noncomputable def c1096trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x146146dd3588752149b74d621c06146dd3588749851b74d621c08526dd358875185035db39dc00006dd3588700949b74d621d28526dd35887
noncomputable def c1096trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 323342543801975) c1096trrl c1096trrr
noncomputable def c1096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 360993844093283) c1096trl c1096trr
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 163337606269455) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x5db7435db0035c00c50000c0000), (unpackWindows 24 3 6 0x6148614a12528400216146214982526000185185126140185148524a148085200948e2906143a148e25238a40a50e29238a000240000), c1096t⟩
theorem c1096tlll_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tlll.values = true := by
  decide +kernel
theorem c1096tllr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tllr.values = true := by
  decide +kernel
theorem c1096tll_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 585633248006780) c1096tlll c1096tllr (by decide +kernel) c1096tlll_closed c1096tllr_closed
theorem c1096tlrl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tlrl.values = true := by
  decide +kernel
theorem c1096tlrr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tlrr.values = true := by
  decide +kernel
theorem c1096tlr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 163420782939466) c1096tlrl c1096tlrr (by decide +kernel) c1096tlrl_closed c1096tlrr_closed
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6683195006265) c1096tll c1096tlr (by decide +kernel) c1096tll_closed c1096tlr_closed
theorem c1096trll_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trll.values = true := by
  decide +kernel
theorem c1096trlr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trlr.values = true := by
  decide +kernel
theorem c1096trl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 360993844093243) c1096trll c1096trlr (by decide +kernel) c1096trll_closed c1096trlr_closed
theorem c1096trrl_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trrl.values = true := by
  decide +kernel
theorem c1096trrr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trrr.values = true := by
  decide +kernel
theorem c1096trr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 323342543801975) c1096trrl c1096trrr (by decide +kernel) c1096trrl_closed c1096trrr_closed
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 360993844093283) c1096trl c1096trr (by decide +kernel) c1096trl_closed c1096trr_closed
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 163337606269455) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 5827183297
noncomputable def c1097tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc703f1003c4ffccfff3300f10ff30f3ccfcf3033cc000c03030ccf333fcc
noncomputable def c1097tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff2cffc8cff203fcb0ff2f3fcb03f230fcb00fdf0fc400fd00fcbc3f2
noncomputable def c1097tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c1097tll c1097tlr
noncomputable def c1097trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f00cf0003cfff3fffcf000f0ffcccff3f3fcc0ff3fffc80033c3fcf3ff3
noncomputable def c1097trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c3fcf33f3fcfcfcff3fc3cf03f3f03cff033c03cf30f3f0fcf
noncomputable def c1097tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49359) c1097trl c1097trr
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1097t⟩
theorem c1097tll_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tll.values = true := by
  decide +kernel
theorem c1097tlr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tlr.values = true := by
  decide +kernel
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c1097tll c1097tlr (by decide +kernel) c1097tll_closed c1097tlr_closed
theorem c1097trl_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097trl.values = true := by
  decide +kernel
theorem c1097trr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097trr.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49359) c1097trl c1097trr (by decide +kernel) c1097trl_closed c1097trr_closed
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 5827191297
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcb0fdc3c40fd0fc8fccff30ccc00c0c30f3300f1
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3fff3003f3f300cc3f33fcf00f
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 8387055297
noncomputable def c1099tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c3ccc0000cc00303330000c03030cc0c33330
noncomputable def c1099tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd003c700f10033733ccc0c30c30c0cf30f3cc
noncomputable def c1099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c1099tll c1099tlr
noncomputable def c1099trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300fcb03f230fc83ccd033370ccd333373ccd
noncomputable def c1099trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cf0ffcf3ff33033f0ff3003cf00f303fcccff3
noncomputable def c1099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1099trl c1099trr
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1099t⟩
theorem c1099tll_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tll.values = true := by
  decide +kernel
theorem c1099tlr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tlr.values = true := by
  decide +kernel
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c1099tll c1099tlr (by decide +kernel) c1099tll_closed c1099tlr_closed
theorem c1099trl_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099trl.values = true := by
  decide +kernel
theorem c1099trr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099trr.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1099trl c1099trr (by decide +kernel) c1099trl_closed c1099trr_closed
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 8387063297
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c433103c4ccc00c0c303cc0fcc
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33c3f20c340cd03c83f3
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 8387079297
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfc03c3f3003c30f0334fcc03c4f3000c0c3033303f2
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 8387095297
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c3f20fcf30f03c4ccc3f3033000c0c303cc00cd
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 8387103297
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc0f20fcb00f03c4fcc0cc4f3000c0c3033300cd
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 8387111297
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd0333400f1ccc3033cc033c73330cc0300330000c330300ccc0330c
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf333cc0ff33033cc033303cf333200cc8333200fc80cf3
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 8387119297
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ccc3f30cf000c0c303cc0ff0
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33c3f30f343f20ccf00f
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 8387135297
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf30330cccc333330000c330300ccc3300c
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033cc0f303fcc03f2303f40cfd333f4c033
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 8387159297
noncomputable def c1107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc0c030330c0c30030000cc0030300c0c3c333303ccc33030000c030300ccc330f0
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f70cfdc03f700f1003f4c0fd3cf3033ccccf33030ccf030030c30c3000f1
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c1107tll c1107tlr
noncomputable def c1107trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3c0cccc333300cc0033c00cc0333c0fc8c3fd00fc803fd0f3f73cfdc0ff4c3f2
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33f30cf3033f330f3cc3fc0cfcc03f3ff30c03ccff303fcf0ff30ffcc330f
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1107t⟩
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  decide +kernel
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 8387175297
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc0fd0fcb00f03c4ccc3f30f3000c0c300fc03f1
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 8387183297
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c3f20fcf30f0fc4fcc03c4f3000c0c3033300fd
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 8387191297
noncomputable def c1110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f0fc83f3cc3cfcc03c4f3000c0c3033300fd
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1110t⟩
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  decide +kernel
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 8387199297
noncomputable def c1111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f0fc83f3cc3cfcc03c4f3000c0c3033300fd
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1111t⟩
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  decide +kernel
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 9679847297
noncomputable def c1112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8f3103c403100c0ccc3f30c31
noncomputable def c1112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00f03383f3003c30f
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tl.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112tr.values = true := by
  decide +kernel
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 9686247297
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c0ce0fcf30f03c4c313cc4ccc00c03303f303f2
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 9689447297
noncomputable def c1114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc3f2033b00f03c43313cc4fcc00c0ccc30c40f2
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1114t⟩
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  decide +kernel
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 9718247297
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fcc3f203fb00f03c4c313cc4ccc00c03f03f303f1
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 9721447297
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03c0fe0fcf30f0fc4f3103c4fcc00c0ccc30c43f2
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 9724647297
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f03f83f3cc3cf3103c4fcc00c0ccc30c43f2
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 9727847297
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f03f83f3cc3cf3103c4fcc00c0ccc30c43f2
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 10947055297
noncomputable def c1119tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32815494000e494004806581c0012e6d207130b806e83492a40001432ea9000050c000000006024a48000180ba920000602f0b800050c
noncomputable def c1119tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x21780003bbb02603736f4c00036874830260000dc5c0000dcda275494000120e175000048300000194e0800039b4382001201b9b080000ca7483
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2299149695269) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1cda006e1b9a01940018000), (unpackWindows 10 3 5 0x2f0ba617baa5254a178013085d4a9280048000), c1119t⟩
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tl.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119tr.values = true := by
  decide +kernel
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 2) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2299149695269) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 10947063297
noncomputable def c1120tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3b6ee9fab3cedbb07eacf136ee9fab3cedba01c2cf3b6e8010b3c4dba01c2cf136ec1fab3c0013a7eac700048065b1c001307eac73b6e800018000000000603aa48000180edba000143136e8010b3c
noncomputable def c1120tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xedbb07e9eabaac00059b20001a7e8e080000065382000107e8e0936ec1fa7aab754000f097aac000060dedb00001836d860000281edaa0016d3158600002810000000ca06ddb0003c75
noncomputable def c1120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4031497919308) c1120tll c1120tlr
noncomputable def c1120trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xe0fd27b56c000205c09b00038170000fd1d20edd500004830000329d20d55b00008174dbba7e9f6bb6ec1fa7da0013a7e9f6800480707daeaaa0041f6bb6a80107da4dbb07e9f6bb6ee9fa7da
noncomputable def c1120trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x26cfd3f5deddb3f4fd77026cfd3fbac09b0e0feebb76c383fbaeddb3f4feeb026c083fbaedd500b3ae3b76c02ceb8edd5020fd57b76c0003b0eddb0003ec3b76c083f55eddb020feeb
noncomputable def c1120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66387239) c1120trl c1120trr
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4083440179634) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a7ea0fd00700020fd3c707820f00ca00140018000), (unpackWindows 11 3 5 0x1db7536ef6d8eab16ed809b76d5eaab6ea80048000), c1120t⟩
theorem c1120tll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tll.values = true := by
  decide +kernel
theorem c1120tlr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlr.values = true := by
  decide +kernel
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4031497919308) c1120tll c1120tlr (by decide +kernel) c1120tll_closed c1120tlr_closed
theorem c1120trl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trl.values = true := by
  decide +kernel
theorem c1120trr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trr.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66387239) c1120trl c1120trr (by decide +kernel) c1120trl_closed c1120trr_closed
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4083440179634) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 10947079297
noncomputable def c1121tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b18800cb54001327eac7136e8072b3c8c620032d53b6e800050c00000000603aa480001808dba00006000048065b1c
noncomputable def c1121tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb7540032b8800049fa382001201c9f6bb1b0003c750000000ca06dd50003c258c6c000f1d40000065382
noncomputable def c1121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3150492781396) c1121tll c1121tlr
noncomputable def c1121trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x393f49e36c000060f026c000e45c0003f47483ec6c0032b8add500004830000329d20faac000060f
noncomputable def c1121trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26c393fbafb1881958dbb762065636eddb0003ecbedba06562ae31b0000eb3ec6c0003ace31881958db
noncomputable def c1121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1335333836971) c1121trl c1121trr
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412429495010) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x127e80390e4f001801940018000), (unpackWindows 12 3 5 0xedba9b76ddb76368c6c04dadd8f6318c636ea80048000), c1121t⟩
theorem c1121tll_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tll.values = true := by
  decide +kernel
theorem c1121tlr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tlr.values = true := by
  decide +kernel
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3150492781396) c1121tll c1121tlr (by decide +kernel) c1121tll_closed c1121tlr_closed
theorem c1121trl_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121trl.values = true := by
  decide +kernel
theorem c1121trr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121trr.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1335333836971) c1121trl c1121trr (by decide +kernel) c1121trl_closed c1121trr_closed
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 2) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412429495010) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 10947095297
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd0333400f1ccc3033cc033c73330cc0300330000c330300ccc0330c
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333ccccf333cc0ff33033cc033303cf333200cc8333200fc80cf3
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 2) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 10947111297
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc800f13033403320cc33330c000c33030cc03033cc
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf03fccc0cf0333c0cf300fc8c033303ccccf3
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 2) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 10947119297
noncomputable def c1124tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0cc3c0f0f0cf3c33330000c33030cf0c33f30
noncomputable def c1124tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc303c0ccf030300c3cfc33ff03ffc3300c
noncomputable def c1124tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1124tlll c1124tllr
noncomputable def c1124tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3333cc0ff333ccc0fc333f0ccc33033cc
noncomputable def c1124tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff34cfcd0ff3433cd30334cccd30f3733cd
noncomputable def c1124tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1124tlrl c1124tlrr
noncomputable def c1124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c1124tll c1124tlr
noncomputable def c1124trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f320cccb33320fccb3c32cc0c80c320f0c80332
noncomputable def c1124trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccccf330fccc3333300cccc3330ccf3333
noncomputable def c1124trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1124trll c1124trlr
noncomputable def c1124trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303ccff33003cc3f3303cc0cf3333cc0ff3
noncomputable def c1124trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3ccccf30f3cc0cf03c3ccf0f0033c0ccf
noncomputable def c1124trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49935) c1124trrl c1124trrr
noncomputable def c1124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1124trl c1124trr
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1124t⟩
theorem c1124tlll_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tlll.values = true := by
  decide +kernel
theorem c1124tllr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tllr.values = true := by
  decide +kernel
theorem c1124tll_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1124tlll c1124tllr (by decide +kernel) c1124tlll_closed c1124tllr_closed
theorem c1124tlrl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tlrl.values = true := by
  decide +kernel
theorem c1124tlrr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tlrr.values = true := by
  decide +kernel
theorem c1124tlr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1124tlrl c1124tlrr (by decide +kernel) c1124tlrl_closed c1124tlrr_closed
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c1124tll c1124tlr (by decide +kernel) c1124tll_closed c1124tlr_closed
theorem c1124trll_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trll.values = true := by
  decide +kernel
theorem c1124trlr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trlr.values = true := by
  decide +kernel
theorem c1124trl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1124trll c1124trlr (by decide +kernel) c1124trll_closed c1124trlr_closed
theorem c1124trrl_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trrl.values = true := by
  decide +kernel
theorem c1124trrr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trrr.values = true := by
  decide +kernel
theorem c1124trr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49935) c1124trrl c1124trrr (by decide +kernel) c1124trrl_closed c1124trrr_closed
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1124trl c1124trr (by decide +kernel) c1124trl_closed c1124trr_closed
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 2) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 10947135297
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc800f1303f403320cc33330c000c33030cc03033cc
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf03fccc0cf0333c0cf300fc8c033303ccccf3
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 2) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
