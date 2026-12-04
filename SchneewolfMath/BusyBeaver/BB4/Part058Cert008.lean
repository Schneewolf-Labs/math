import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c1067M : Machine 4 := unpackMachine4 23233893287
noncomputable def c1067tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c033c0c00c033300c0030300c00000030003c000c0c0
noncomputable def c1067tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc40331c0cc4c331f033000310033300cc303330031
noncomputable def c1067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c1067tll c1067tlr
noncomputable def c1067trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cb303dc00c83032000f7003dcccc4f331fccc4303d
noncomputable def c1067trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00fcc003f000c003fcc3c8f0f2303cbc0f20c3cbf0f2
noncomputable def c1067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1067trl c1067trr
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1067t⟩
theorem c1067tll_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tll.values = true := by
  decide +kernel
theorem c1067tlr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tlr.values = true := by
  decide +kernel
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c1067tll c1067tlr (by decide +kernel) c1067tll_closed c1067tlr_closed
theorem c1067trl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trl.values = true := by
  decide +kernel
theorem c1067trr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trr.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1067trl c1067trr (by decide +kernel) c1067trl_closed c1067trr_closed
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 23617893287
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc3203cb00303300310003c003030c3d
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 23809893287
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130c4cccf330031f0300cc0003c0030330cc
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffcf2c0cc03f03cb0f2f0f4c32f0c8cf2
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 23873893287
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303300fc0f230f4c32c3cb0cc00c4c0c0003c000333031
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 23937893287
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130f4cccf330031f0300cc0003c0030330cc
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc33f0cc03f33cbcf230c80f2c3cb033
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 24449893287
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c33100cc70331000c700ccf03330031fc033c0c03c03000c000000f000c030000cc
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003ff030c003f0030ff0f2f000f00c30c3cb303d0c0cb003dfccc4003d0c0f730f2
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 25089893287
noncomputable def c1073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3203cc0310003c000330c3d
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1073t⟩
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  decide +kernel
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 142693367
noncomputable def c1074tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc333cc0f033f0c03030c00003c00fc00cc0
noncomputable def c1074tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7f3103c403d0cc7331f330031c0c4f31
noncomputable def c1074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1074tll c1074tlr
noncomputable def c1074trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb3323ccbf32fcf4c320cf733d3cf4332
noncomputable def c1074trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f003cc0c0c3cc38f0e303bc0e0c3bf0e
noncomputable def c1074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1074trl c1074trr
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1074t⟩
theorem c1074tll_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tll.values = true := by
  decide +kernel
theorem c1074tlr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tlr.values = true := by
  decide +kernel
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1074tll c1074tlr (by decide +kernel) c1074tll_closed c1074tlr_closed
theorem c1074trl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074trl.values = true := by
  decide +kernel
theorem c1074trr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074trr.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1074trl c1074trr (by decide +kernel) c1074trl_closed c1074trr_closed
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 206693367
noncomputable def c1075tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc30c0c3303cc0f033f000303c000000c003c030c0
noncomputable def c1075tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f403d3cc7f31c0f70310cc7cccc330ccc00c7331
noncomputable def c1075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1075tll c1075tlr
noncomputable def c1075trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf200380f23ccbf3233c8c320ccbf3dccf4f3d00cb332
noncomputable def c1075trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3c00c303cc0cf0efc3830e303bc0ecc38003
noncomputable def c1075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c1075trl c1075trr
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1075t⟩
theorem c1075tll_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tll.values = true := by
  decide +kernel
theorem c1075tlr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tlr.values = true := by
  decide +kernel
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1075tll c1075tlr (by decide +kernel) c1075tll_closed c1075tlr_closed
theorem c1075trl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075trl.values = true := by
  decide +kernel
theorem c1075trr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075trr.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c1075trl c1075trr (by decide +kernel) c1075trl_closed c1075trr_closed
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 782693367
noncomputable def c1076tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc333cc0f033f0c03030c00003c00fc00cc0
noncomputable def c1076tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4f31fcc4cf130c4331f330031c0c7331
noncomputable def c1076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1076tll c1076tlr
noncomputable def c1076trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32fcf4c320cf733d3cf7c32
noncomputable def c1076trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf033cccc0f3cc38f0e303bc0e0c3bf0e
noncomputable def c1076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1076trl c1076trr
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1076t⟩
theorem c1076tll_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tll.values = true := by
  decide +kernel
theorem c1076tlr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tlr.values = true := by
  decide +kernel
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1076tll c1076tlr (by decide +kernel) c1076tll_closed c1076tlr_closed
theorem c1076trl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076trl.values = true := by
  decide +kernel
theorem c1076trr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076trr.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1076trl c1076trr (by decide +kernel) c1076trl_closed c1076trr_closed
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 846693367
noncomputable def c1077tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0f033f0c03030c00003c00fc00cc0
noncomputable def c1077tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4f31fcc4c3dc0c43313333ccc00c7331
noncomputable def c1077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c1077tll c1077tlr
noncomputable def c1077trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8f32fcc8cf230c8332ccf4f3dfcf7332
noncomputable def c1077trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0cf33303ccf0ef03830ecc3bf0e
noncomputable def c1077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1077trl c1077trr
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1077t⟩
theorem c1077tll_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tll.values = true := by
  decide +kernel
theorem c1077tlr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tlr.values = true := by
  decide +kernel
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c1077tll c1077tlr (by decide +kernel) c1077tll_closed c1077tlr_closed
theorem c1077trl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077trl.values = true := by
  decide +kernel
theorem c1077trr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077trr.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1077trl c1077trr (by decide +kernel) c1077trl_closed c1077trr_closed
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 1310693367
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0f033f0cfc000c00003c000c00cc0
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3233c8c0e3cf4c320cc4c3d0cf4332
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 2590693367
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7c0cfc300cc0300cc00003c00fc03cc0
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cc8cf23038c3230f433d3cf4332
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 3870693367
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330031f303c0cfc33f000303c000000c003c00cc0
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e003c3323cc8cf23cf403200f4c3d0cf4c32
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 7710693367
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7c0cfc300cc0300cc00003c00fc03cc0
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cc8cf23038c3230f433d3cf4332
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 8990693367
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7c0cfc300cc0300cc00003c00fc03cc0
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cc8cf23038c3230f433d3cf4332
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 10270693367
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330031f303c0cfc33f000303c000000c003c00cc0
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e003c3323cc8cf23cf403200f4c3d0cf4c32
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 14110693367
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c0330cc0f303c0c3c03f000000c00f0000c0
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00fc3323cc8cf20cf4f3d0cc403d30f4c32
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 16670693367
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7c0cfc300cc0300cc00003c00fc03cc0
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cc8cf23038c3230f433d3cf4332
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 20510693367
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7c0cfc300cc0300cc00003c00fc03cc0
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cc8cf23038c3230f433d3cf4332
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 21790693367
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc7c0cfc300cc0300cc00003c00fc03cc0
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf23038f0e30c833230f433d3cf4f32
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 174693367
noncomputable def c1088tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc333cc0f033f0c03030c00003c00fc00cc0
noncomputable def c1088tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7f31c3c703d0cc7331f330031c0c4f31
noncomputable def c1088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1088tll c1088tlr
noncomputable def c1088trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb3323ccbf32fcf4c320cf733d3cf4332
noncomputable def c1088trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30fc03fc0ccc3ccf8f3e30fbc3e0cfbf3e
noncomputable def c1088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1088trl c1088trr
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1088t⟩
theorem c1088tll_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tll.values = true := by
  decide +kernel
theorem c1088tlr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tlr.values = true := by
  decide +kernel
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1088tll c1088tlr (by decide +kernel) c1088tll_closed c1088tlr_closed
theorem c1088trl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trl.values = true := by
  decide +kernel
theorem c1088trr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088trr.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1088trl c1088trr (by decide +kernel) c1088trl_closed c1088trr_closed
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 238693367
noncomputable def c1089tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc30c0c3303cc0f033f000303c000000c003c030c0
noncomputable def c1089tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f403d3cc7f31c0f70310cc7cccc330ccc00c7331
noncomputable def c1089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1089tll c1089tlr
noncomputable def c1089trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf200fb0f23ccbf3233c8c320ccbf3dccf4f3dc0cb332
noncomputable def c1089trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00cf03fc0cf3efcf833e30fbc3eccf8c03
noncomputable def c1089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1089trl c1089trr
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1089t⟩
theorem c1089tll_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tll.values = true := by
  decide +kernel
theorem c1089tlr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tlr.values = true := by
  decide +kernel
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1089tll c1089tlr (by decide +kernel) c1089tll_closed c1089tlr_closed
theorem c1089trl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trl.values = true := by
  decide +kernel
theorem c1089trr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089trr.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1089trl c1089trr (by decide +kernel) c1089trl_closed c1089trr_closed
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 814693367
noncomputable def c1090tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf303c0cfc300c00003c00fc00cc0
noncomputable def c1090tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf130f4331f330031f0c7f31
noncomputable def c1090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1090tll c1090tlr
noncomputable def c1090trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf23ccbf3233cbc323cf7f3d30c8332
noncomputable def c1090trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cff3ef0f833e3cfbc33
noncomputable def c1090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1090trl c1090trr
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1090t⟩
theorem c1090tll_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tll.values = true := by
  decide +kernel
theorem c1090tlr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tlr.values = true := by
  decide +kernel
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1090tll c1090tlr (by decide +kernel) c1090tll_closed c1090tlr_closed
theorem c1090trl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090trl.values = true := by
  decide +kernel
theorem c1090trr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090trr.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1090trl c1090trr (by decide +kernel) c1090trl_closed c1090trr_closed
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 878693367
noncomputable def c1091tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc33cc0f0300c00003c00fc00cc0
noncomputable def c1091tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf43313333ccc00c4c3d
noncomputable def c1091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1091tll c1091tlr
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cff3333cff3e0cf8f3ef0ccc3e33cbcf23cc8c32f0c8332fccbc3e
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1091t⟩
theorem c1091tll_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tll.values = true := by
  decide +kernel
theorem c1091tlr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tlr.values = true := by
  decide +kernel
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1091tll c1091tlr (by decide +kernel) c1091tll_closed c1091tlr_closed
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 1342693367
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0c0333c0cf30000c0c33f000303c000000c003c00cc0
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f80cf0cc8f3233c8f3d00c8c3d0cc403d0cf4c32
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 2622693367
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7c0cfc300cc0300cc00003c00fc03cc0
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3233c8c3e3cf4c3200f4c3d0cf4332
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 7742693367
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0f033f0cfc000c00003c000c00cc0
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf3233c8c3e3cf4c320cc4c3d0cf4332
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 9022693367
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7c0cfc300cc0300cc00003c00fc03cc0
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cc8cf230f8c3230f433d3cf4332
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 10302693367
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7c0cfc300cc0300cc00003c00fc03cc0
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cc8cf230f8c3230f433d3cf4332
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 15422693367
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7c0cfc300cc0300cc00003c00fc03cc0
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cc8cf230f8c3230f433d3cf4332
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 16702693367
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7c0cfc300cc0300cc00003c00fc03cc0
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccf230f8f3e30c833230f433d3cf4f32
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 20542693367
noncomputable def c1099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf333c0c3f03fc0fc30cc0f303f000003c0003003c0
noncomputable def c1099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3e03fcff23cc8cf230f8f3d30c8c3d00c43310cf4332
noncomputable def c1099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1099tl c1099tr
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099tl_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tl.values = true := by
  decide +kernel
theorem c1099tr_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099tr.values = true := by
  decide +kernel
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1099tl c1099tr (by decide +kernel) c1099tl_closed c1099tr_closed
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 21822693367
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x331ff300310333c0cfc33ccc3f00cc0f303f000003c000303fc0
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33f8c3e3cf8ffe33c83323cc8f3d30f433d30c8ff2
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 2625893387
noncomputable def c1101tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330f00cfc030c0c000000f00000303c0c0
noncomputable def c1101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc43331cccc7c031f03300031300c40331
noncomputable def c1101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c1101tll c1101tlr
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc03f300f3c03ff303ccc0cf3030c03c03033c3cbf0f2cc0c8303dcc0f430320c3c83303
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1101t⟩
theorem c1101tll_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tll.values = true := by
  decide +kernel
theorem c1101tlr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tlr.values = true := by
  decide +kernel
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c1101tll c1101tlr (by decide +kernel) c1101tll_closed c1101tlr_closed
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 21825893387
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf033f0c0333cc00f03f000003c000303fc0
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfccf23fc830303f4c320cc4c3d3cf4f32
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 136293387
noncomputable def c1103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0cf033038c3d30c830303c4031c0c40cc0003c00c3330f1
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1103t⟩
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  decide +kernel
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 142693387
noncomputable def c1104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f3033038c3d30cb00303c4031c0c40cc0003c00c3330f1
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1104t⟩
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  decide +kernel
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 149093387
noncomputable def c1105t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c0cc3d30c8c0e03300310003c0000300f1
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1105t⟩
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 1) c1105t.values = true := by
  decide +kernel
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 165093387
noncomputable def c1106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f4c3230f80310003c0003300f1
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1106t⟩
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 1) c1106t.values = true := by
  decide +kernel
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 174693387
noncomputable def c1107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c7c031003c7c0cc00000f000003300031
noncomputable def c1107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0cf00300c0c303ecc0f43032cc0cb303e
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3f00), c1107t⟩
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  decide +kernel
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 181093387
noncomputable def c1108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f4c3230f80310003c0003300f1
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1108t⟩
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  decide +kernel
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 2753893387
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc3203c830303300310003c003030c3d
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 1) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 5313893387
noncomputable def c1110tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0ccc0330c0ccfc033300c3c03000ccf030300c030300f00000000300000300300c
noncomputable def c1110tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f40032c00f7f331000f4303dcccc7c3310ccc70331c00c4033130cc4f331
noncomputable def c1110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1110tll c1110tlr
noncomputable def c1110trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf000c0303c000ff0f20000cc003cc3cbc0f20c3cb00f20c0c800f2303c8f0f2
noncomputable def c1110trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03ff00f0c03cc00ff003f300f0003cf303fcc0c330330c0fc303ccc0f000f
noncomputable def c1110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197379) c1110trl c1110trr
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1110t⟩
theorem c1110tll_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tll.values = true := by
  decide +kernel
theorem c1110tlr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tlr.values = true := by
  decide +kernel
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1110tll c1110tlr (by decide +kernel) c1110tll_closed c1110tlr_closed
theorem c1110trl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110trl.values = true := by
  decide +kernel
theorem c1110trr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110trr.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197379) c1110trl c1110trr (by decide +kernel) c1110trl_closed c1110trr_closed
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 18113893387
noncomputable def c1111tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3330c3c030330c0c0333cc03f303300c0330330c03c300f0000000330000c3003cc0
noncomputable def c1111tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4c33d0c0f4c03df00f7303d000c4ccccf3333c0cc00330c0cc033300331
noncomputable def c1111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c1111tll c1111tlr
noncomputable def c1111trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330030f3c83003333c830f2033cbccf2303c83032003c8c0320ccf7333df00cbc0f2
noncomputable def c1111trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff3c3f330ff303f030ffcc3ff00fc003f300ff330300c0c33033cc0c303f
noncomputable def c1111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c1111trl c1111trr
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246589) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c1111t⟩
theorem c1111tll_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tll.values = true := by
  decide +kernel
theorem c1111tlr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tlr.values = true := by
  decide +kernel
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c1111tll c1111tlr (by decide +kernel) c1111tll_closed c1111tlr_closed
theorem c1111trl_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trl.values = true := by
  decide +kernel
theorem c1111trr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111trr.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c1111trl c1111trr (by decide +kernel) c1111trl_closed c1111trr_closed
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 2) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246589) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 23233893387
noncomputable def c1112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203c830303300310003c003030c3d
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1112t⟩
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 1) c1112t.values = true := by
  decide +kernel
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 2817893387
noncomputable def c1113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30c8303030c0310003c000330c3d
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1113t⟩
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 1) c1113t.values = true := by
  decide +kernel
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 4097893387
noncomputable def c1114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc30c0c3303cc0f033f000303c000000c003c030c0
noncomputable def c1114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f403d3cc7f31c0f70310cc7cccc330ccc00c7331
noncomputable def c1114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1114tll c1114tlr
noncomputable def c1114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80f2ccc8f32c3cb03230cbf3dccf4f3d00c8332
noncomputable def c1114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f303fc0fcc3f0c3003ff03cc0cf03030f00f
noncomputable def c1114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1114trl c1114trr
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1114t⟩
theorem c1114tll_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tll.values = true := by
  decide +kernel
theorem c1114tlr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tlr.values = true := by
  decide +kernel
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1114tll c1114tlr (by decide +kernel) c1114tll_closed c1114tlr_closed
theorem c1114trl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114trl.values = true := by
  decide +kernel
theorem c1114trr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114trr.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1114trl c1114trr (by decide +kernel) c1114trl_closed c1114trr_closed
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 16897893387
noncomputable def c1115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30c8303030c0310003c000330c3d
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1115t⟩
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  decide +kernel
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 23297893387
noncomputable def c1116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fcc3203c830303300310003c003030c3d
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1116t⟩
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 1) c1116t.values = true := by
  decide +kernel
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 385893387
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf320c0cc3d3cf4c32f3000cc0003c00fc00031
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 449893387
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf320c0cc3d3cf4c32f3000cc0003c00fc00031
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 1793893387
noncomputable def c1119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c03c03f000303c0000030003003300
noncomputable def c1119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33100c4c31f0c4cccf033f0c0333ccc
noncomputable def c1119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15552) c1119tll c1119tlr
noncomputable def c1119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fcf403230cbc3dfcc403d30f4f3d
noncomputable def c1119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c303fcc8cf2f3c8c0f
noncomputable def c1119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1119trl c1119trr
noncomputable def c1119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1119tl c1119tr
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1119t⟩
theorem c1119tll_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tll.values = true := by
  decide +kernel
theorem c1119tlr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tlr.values = true := by
  decide +kernel
theorem c1119tl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15552) c1119tll c1119tlr (by decide +kernel) c1119tll_closed c1119tlr_closed
theorem c1119trl_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119trl.values = true := by
  decide +kernel
theorem c1119trr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119trr.values = true := by
  decide +kernel
theorem c1119tr_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1119trl c1119trr (by decide +kernel) c1119trl_closed c1119trr_closed
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1119tl c1119tr (by decide +kernel) c1119tl_closed c1119tr_closed
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 4353893387
noncomputable def c1120tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00cc0333003cc033c000000330003c000fc00
noncomputable def c1120tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x313f030f30c003333cc0cc3000cc00f300f00c
noncomputable def c1120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12480) c1120tll c1120tlr
noncomputable def c1120trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303200cf4c33d300c8cc3d300f4303d030f43c3d
noncomputable def c1120trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03c03030c03c30f2330c83c3230cc83cf2
noncomputable def c1120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1120trl c1120trr
noncomputable def c1120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1120tl c1120tr
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1120t⟩
theorem c1120tll_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tll.values = true := by
  decide +kernel
theorem c1120tlr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tlr.values = true := by
  decide +kernel
theorem c1120tl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12480) c1120tll c1120tlr (by decide +kernel) c1120tll_closed c1120tlr_closed
theorem c1120trl_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trl.values = true := by
  decide +kernel
theorem c1120trr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120trr.values = true := by
  decide +kernel
theorem c1120tr_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1120trl c1120trr (by decide +kernel) c1120trl_closed c1120trr_closed
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 2) c1120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1120tl c1120tr (by decide +kernel) c1120tl_closed c1120tr_closed
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 5633893387
noncomputable def c1121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc00c7cc0f033f0c3c03f000000c00f0000c0
noncomputable def c1121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303303ccf2c00c30300c8c3200f4c3d3cf4f32
noncomputable def c1121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1121tl c1121tr
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121tl_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tl.values = true := by
  decide +kernel
theorem c1121tr_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121tr.values = true := by
  decide +kernel
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1121tl c1121tr (by decide +kernel) c1121tl_closed c1121tr_closed
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
noncomputable def c1122M : Machine 4 := unpackMachine4 8193893387
noncomputable def c1122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c0333cc00033c0c3c03f000000c00f0000c0
noncomputable def c1122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303303cf3233c80033cf40320cc403d30f4c32
noncomputable def c1122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1122tl c1122tr
noncomputable def c1122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1122t⟩
theorem c1122tl_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tl.values = true := by
  decide +kernel
theorem c1122tr_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122tr.values = true := by
  decide +kernel
theorem c1122t_closed : every (GhostNGram.checkLocal c1122M c1122S 1) c1122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1122tl c1122tr (by decide +kernel) c1122tl_closed c1122tr_closed
noncomputable def c1122 : VerifiedNonhalting4 := ⟨c1122M,
  GhostNGram.check_neverHalts c1122M c1122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1122t_closed)⟩
noncomputable def c1123M : Machine 4 := unpackMachine4 9473893387
noncomputable def c1123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0f033f0c3c03f000000c00f0000c0
noncomputable def c1123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cf3233c83033cf40320cc403d30f4c32
noncomputable def c1123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1123tl c1123tr
noncomputable def c1123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1123t⟩
theorem c1123tl_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tl.values = true := by
  decide +kernel
theorem c1123tr_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123tr.values = true := by
  decide +kernel
theorem c1123t_closed : every (GhostNGram.checkLocal c1123M c1123S 1) c1123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1123tl c1123tr (by decide +kernel) c1123tl_closed c1123tr_closed
noncomputable def c1123 : VerifiedNonhalting4 := ⟨c1123M,
  GhostNGram.check_neverHalts c1123M c1123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1123t_closed)⟩
noncomputable def c1124M : Machine 4 := unpackMachine4 12033893387
noncomputable def c1124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc00c7cc0f033f0c3c03f000000c00f0000c0
noncomputable def c1124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303ccf2000c30300c8c3200f4c3d3cf4f32
noncomputable def c1124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1124tl c1124tr
noncomputable def c1124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1124t⟩
theorem c1124tl_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tl.values = true := by
  decide +kernel
theorem c1124tr_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124tr.values = true := by
  decide +kernel
theorem c1124t_closed : every (GhostNGram.checkLocal c1124M c1124S 1) c1124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1124tl c1124tr (by decide +kernel) c1124tl_closed c1124tr_closed
noncomputable def c1124 : VerifiedNonhalting4 := ⟨c1124M,
  GhostNGram.check_neverHalts c1124M c1124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1124t_closed)⟩
noncomputable def c1125M : Machine 4 := unpackMachine4 14593893387
noncomputable def c1125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0f033f0c3c03f000000c00f0000c0
noncomputable def c1125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcf3233c83033cf40320cc403d30f4c32
noncomputable def c1125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1125tl c1125tr
noncomputable def c1125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1125t⟩
theorem c1125tl_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tl.values = true := by
  decide +kernel
theorem c1125tr_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125tr.values = true := by
  decide +kernel
theorem c1125t_closed : every (GhostNGram.checkLocal c1125M c1125S 1) c1125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1125tl c1125tr (by decide +kernel) c1125tl_closed c1125tr_closed
noncomputable def c1125 : VerifiedNonhalting4 := ⟨c1125M,
  GhostNGram.check_neverHalts c1125M c1125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1125t_closed)⟩
noncomputable def c1126M : Machine 4 := unpackMachine4 17153893387
noncomputable def c1126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f433100f7ccc0330ccc00c7c0c0303cc03c000003003c00fc03f0c
noncomputable def c1126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30ffcf20c0fc3ffccbc323cc80323cf7f3d30c8cf2
noncomputable def c1126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1126tl c1126tr
noncomputable def c1126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1126t⟩
theorem c1126tl_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tl.values = true := by
  decide +kernel
theorem c1126tr_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126tr.values = true := by
  decide +kernel
theorem c1126t_closed : every (GhostNGram.checkLocal c1126M c1126S 1) c1126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1126tl c1126tr (by decide +kernel) c1126tl_closed c1126tr_closed
noncomputable def c1126 : VerifiedNonhalting4 := ⟨c1126M,
  GhostNGram.check_neverHalts c1126M c1126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1126t_closed)⟩
noncomputable def c1127M : Machine 4 := unpackMachine4 20993893387
noncomputable def c1127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0f033f0c3c03f000000c00f0000c0
noncomputable def c1127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcf3233c83033cf40320cc403d30f4c32
noncomputable def c1127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1127tl c1127tr
noncomputable def c1127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1127t⟩
theorem c1127tl_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tl.values = true := by
  decide +kernel
theorem c1127tr_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127tr.values = true := by
  decide +kernel
theorem c1127t_closed : every (GhostNGram.checkLocal c1127M c1127S 1) c1127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1127tl c1127tr (by decide +kernel) c1127tl_closed c1127tr_closed
noncomputable def c1127 : VerifiedNonhalting4 := ⟨c1127M,
  GhostNGram.check_neverHalts c1127M c1127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1127t_closed)⟩
noncomputable def c1128M : Machine 4 := unpackMachine4 22273893387
noncomputable def c1128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333fccfc33fc0f0300ccf303f000303c000000c003c003c0
noncomputable def c1128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcff23cc8cf20c0c0fd00c8c3d0cc403d3cf4c32
noncomputable def c1128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1128tl c1128tr
noncomputable def c1128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1128t⟩
theorem c1128tl_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tl.values = true := by
  decide +kernel
theorem c1128tr_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128tr.values = true := by
  decide +kernel
theorem c1128t_closed : every (GhostNGram.checkLocal c1128M c1128S 1) c1128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1128tl c1128tr (by decide +kernel) c1128tl_closed c1128tr_closed
noncomputable def c1128 : VerifiedNonhalting4 := ⟨c1128M,
  GhostNGram.check_neverHalts c1128M c1128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1128t_closed)⟩
noncomputable def c1129M : Machine 4 := unpackMachine4 24833893387
noncomputable def c1129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc7cccff33f0cff03c0c0333cc00300cc03c000003003c00fc00fc0
noncomputable def c1129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f0c0ccf23fc83c30cc803230c833d00f4c3d3cf4f32
noncomputable def c1129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1129tl c1129tr
noncomputable def c1129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1129t⟩
theorem c1129tl_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tl.values = true := by
  decide +kernel
theorem c1129tr_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129tr.values = true := by
  decide +kernel
theorem c1129t_closed : every (GhostNGram.checkLocal c1129M c1129S 1) c1129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1129tl c1129tr (by decide +kernel) c1129tl_closed c1129tr_closed
noncomputable def c1129 : VerifiedNonhalting4 := ⟨c1129M,
  GhostNGram.check_neverHalts c1129M c1129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1129t_closed)⟩
noncomputable def c1130M : Machine 4 := unpackMachine4 577893387
noncomputable def c1130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3033cf4c323cc80cc00c7f000003c00f300c3d
noncomputable def c1130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1130t⟩
theorem c1130t_closed : every (GhostNGram.checkLocal c1130M c1130S 1) c1130t.values = true := by
  decide +kernel
noncomputable def c1130 : VerifiedNonhalting4 := ⟨c1130M,
  GhostNGram.check_neverHalts c1130M c1130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1130t_closed)⟩
noncomputable def c1131M : Machine 4 := unpackMachine4 3265893387
noncomputable def c1131tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0303cc03f300f0c000000f0000c3000cc0
noncomputable def c1131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc4c03100cc4cccc00330c0cc033300031
noncomputable def c1131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c1131tll c1131tlr
noncomputable def c1131trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cb30320c3cb333dcc0f4033d0ccf43032
noncomputable def c1131trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf03f300f0f03f3333cf3c803330cccc300f
noncomputable def c1131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1131trl c1131trr
noncomputable def c1131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1131tl c1131tr
noncomputable def c1131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1131t⟩
theorem c1131tll_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tll.values = true := by
  decide +kernel
theorem c1131tlr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tlr.values = true := by
  decide +kernel
theorem c1131tl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c1131tll c1131tlr (by decide +kernel) c1131tll_closed c1131tlr_closed
theorem c1131trl_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trl.values = true := by
  decide +kernel
theorem c1131trr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131trr.values = true := by
  decide +kernel
theorem c1131tr_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1131trl c1131trr (by decide +kernel) c1131trl_closed c1131trr_closed
theorem c1131t_closed : every (GhostNGram.checkLocal c1131M c1131S 2) c1131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1131tl c1131tr (by decide +kernel) c1131tl_closed c1131tr_closed
noncomputable def c1131 : VerifiedNonhalting4 := ⟨c1131M,
  GhostNGram.check_neverHalts c1131M c1131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1131t_closed)⟩
noncomputable def c1132M : Machine 4 := unpackMachine4 22465893387
noncomputable def c1132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf333c0c3f03fc0fc30cc0f303f000003c0003003c0
noncomputable def c1132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfcff23cc8cf20cccf3d03f4c3d00c43310cf4c32
noncomputable def c1132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1132tl c1132tr
noncomputable def c1132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1132t⟩
theorem c1132tl_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tl.values = true := by
  decide +kernel
theorem c1132tr_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132tr.values = true := by
  decide +kernel
theorem c1132t_closed : every (GhostNGram.checkLocal c1132M c1132S 1) c1132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1132tl c1132tr (by decide +kernel) c1132tl_closed c1132tr_closed
noncomputable def c1132 : VerifiedNonhalting4 := ⟨c1132M,
  GhostNGram.check_neverHalts c1132M c1132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1132t_closed)⟩
noncomputable def c1133M : Machine 4 := unpackMachine4 776293387
noncomputable def c1133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c7c0310c3c7c0cc00000f000003300031
noncomputable def c1133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcccc03333ccccf00ecc0f43032cc0cbf00e
noncomputable def c1133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1133tl c1133tr
noncomputable def c1133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1133t⟩
theorem c1133tl_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tl.values = true := by
  decide +kernel
theorem c1133tr_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133tr.values = true := by
  decide +kernel
theorem c1133t_closed : every (GhostNGram.checkLocal c1133M c1133S 2) c1133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1133tl c1133tr (by decide +kernel) c1133tl_closed c1133tr_closed
noncomputable def c1133 : VerifiedNonhalting4 := ⟨c1133M,
  GhostNGram.check_neverHalts c1133M c1133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1133t_closed)⟩
noncomputable def c1134M : Machine 4 := unpackMachine4 792293387
noncomputable def c1134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33330f4c32f0380310003c000330cf1
noncomputable def c1134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1134t⟩
theorem c1134t_closed : every (GhostNGram.checkLocal c1134M c1134S 1) c1134t.values = true := by
  decide +kernel
noncomputable def c1134 : VerifiedNonhalting4 := ⟨c1134M,
  GhostNGram.check_neverHalts c1134M c1134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1134t_closed)⟩
noncomputable def c1135M : Machine 4 := unpackMachine4 824293387
noncomputable def c1135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f3fbffe30c8cfd3ff7c3e3fc403133c40cc0003c000f30c3d
noncomputable def c1135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1135t⟩
theorem c1135t_closed : every (GhostNGram.checkLocal c1135M c1135S 1) c1135t.values = true := by
  decide +kernel
noncomputable def c1135 : VerifiedNonhalting4 := ⟨c1135M,
  GhostNGram.check_neverHalts c1135M c1135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1135t_closed)⟩
noncomputable def c1136M : Machine 4 := unpackMachine4 3393893387
noncomputable def c1136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303d0c0cbc031000c4c0310c0f400cc30330f00c00000f000fc033c0cc
noncomputable def c1136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03ff00ffcccc300fcc03c3333ccccff0f20c3c8f0f200cccf333
noncomputable def c1136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1136tl c1136tr
noncomputable def c1136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1136t⟩
theorem c1136tl_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tl.values = true := by
  decide +kernel
theorem c1136tr_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136tr.values = true := by
  decide +kernel
theorem c1136t_closed : every (GhostNGram.checkLocal c1136M c1136S 2) c1136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1136tl c1136tr (by decide +kernel) c1136tl_closed c1136tr_closed
noncomputable def c1136 : VerifiedNonhalting4 := ⟨c1136M,
  GhostNGram.check_neverHalts c1136M c1136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1136t_closed)⟩
noncomputable def c1137M : Machine 4 := unpackMachine4 5953893387
noncomputable def c1137tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330320c3cb303d000c4303d0c0c800cc30330f00c00000f000fc033c0cc
noncomputable def c1137tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c03ff00ffcccc300fcc03c3333ccccfc033fc3c8c03300cccf333
noncomputable def c1137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1137tl c1137tr
noncomputable def c1137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1137t⟩
theorem c1137tl_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tl.values = true := by
  decide +kernel
theorem c1137tr_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137tr.values = true := by
  decide +kernel
theorem c1137t_closed : every (GhostNGram.checkLocal c1137M c1137S 2) c1137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1137tl c1137tr (by decide +kernel) c1137tl_closed c1137tr_closed
noncomputable def c1137 : VerifiedNonhalting4 := ⟨c1137M,
  GhostNGram.check_neverHalts c1137M c1137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1137t_closed)⟩
noncomputable def c1138M : Machine 4 := unpackMachine4 22593893387
noncomputable def c1138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0cfc300ccf3003c00003c00fc03fc0
noncomputable def c1138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfccf23fc833303f4c320cc4c3d3cf4f32
noncomputable def c1138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1138tl c1138tr
noncomputable def c1138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1138t⟩
theorem c1138tl_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tl.values = true := by
  decide +kernel
theorem c1138tr_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138tr.values = true := by
  decide +kernel
theorem c1138t_closed : every (GhostNGram.checkLocal c1138M c1138S 1) c1138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1138tl c1138tr (by decide +kernel) c1138tl_closed c1138tr_closed
noncomputable def c1138 : VerifiedNonhalting4 := ⟨c1138M,
  GhostNGram.check_neverHalts c1138M c1138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1138t_closed)⟩
noncomputable def c1139M : Machine 4 := unpackMachine4 3457893387
noncomputable def c1139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f7c0310c0f7c0cc00000f000003300031
noncomputable def c1139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03ff0f33c03ff333cc0c803333cccc30f3
noncomputable def c1139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1139tl c1139tr
noncomputable def c1139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1139t⟩
theorem c1139tl_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tl.values = true := by
  decide +kernel
theorem c1139tr_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139tr.values = true := by
  decide +kernel
theorem c1139t_closed : every (GhostNGram.checkLocal c1139M c1139S 2) c1139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1139tl c1139tr (by decide +kernel) c1139tl_closed c1139tr_closed
noncomputable def c1139 : VerifiedNonhalting4 := ⟨c1139M,
  GhostNGram.check_neverHalts c1139M c1139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1139t_closed)⟩
noncomputable def c1140M : Machine 4 := unpackMachine4 4737893387
noncomputable def c1140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc30c0c3303cc0f033f000303c000000c003c030c0
noncomputable def c1140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f403d3cc7f31c0f70310cc7cccc330ccc00c7331
noncomputable def c1140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1140tll c1140tlr
noncomputable def c1140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c80f2ccc8f32c3cb03230cbf3dccf4f3d00c8332
noncomputable def c1140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f303fc0fcc3fcf3003ff33ccccf3333cf00f
noncomputable def c1140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1140trl c1140trr
noncomputable def c1140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1140tl c1140tr
noncomputable def c1140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1140t⟩
theorem c1140tll_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tll.values = true := by
  decide +kernel
theorem c1140tlr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tlr.values = true := by
  decide +kernel
theorem c1140tl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1140tll c1140tlr (by decide +kernel) c1140tll_closed c1140tlr_closed
theorem c1140trl_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trl.values = true := by
  decide +kernel
theorem c1140trr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140trr.values = true := by
  decide +kernel
theorem c1140tr_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1140trl c1140trr (by decide +kernel) c1140trl_closed c1140trr_closed
theorem c1140t_closed : every (GhostNGram.checkLocal c1140M c1140S 1) c1140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1140tl c1140tr (by decide +kernel) c1140tl_closed c1140tr_closed
noncomputable def c1140 : VerifiedNonhalting4 := ⟨c1140M,
  GhostNGram.check_neverHalts c1140M c1140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1140t_closed)⟩
noncomputable def c1141M : Machine 4 := unpackMachine4 17537893387
noncomputable def c1141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c803130f7c3d0330ccc0003c00f033ccc
noncomputable def c1141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfccf333cbcf20cccc3f
noncomputable def c1141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1141tl c1141tr
noncomputable def c1141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1141t⟩
theorem c1141tl_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tl.values = true := by
  decide +kernel
theorem c1141tr_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141tr.values = true := by
  decide +kernel
theorem c1141t_closed : every (GhostNGram.checkLocal c1141M c1141S 1) c1141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1141tl c1141tr (by decide +kernel) c1141tl_closed c1141tr_closed
noncomputable def c1141 : VerifiedNonhalting4 := ⟨c1141M,
  GhostNGram.check_neverHalts c1141M c1141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1141t_closed)⟩
noncomputable def c1142M : Machine 4 := unpackMachine4 22657893387
noncomputable def c1142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33ccc320cccff333f403130f40cc0003c000f30ffd
noncomputable def c1142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1142t⟩
theorem c1142t_closed : every (GhostNGram.checkLocal c1142M c1142S 1) c1142t.values = true := by
  decide +kernel
noncomputable def c1142 : VerifiedNonhalting4 := ⟨c1142M,
  GhostNGram.check_neverHalts c1142M c1142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1142t_closed)⟩
noncomputable def c1143M : Machine 4 := unpackMachine4 3585893387
noncomputable def c1143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc4303d300c4cccc000c4033130330f30c003300cc000000f0003c0300ccc
noncomputable def c1143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fcf03c300f0cccf3333cc03c3cf2cf3c830f20c0cb3032cc3c80333
noncomputable def c1143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1143tl c1143tr
noncomputable def c1143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1143t⟩
theorem c1143tl_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tl.values = true := by
  decide +kernel
theorem c1143tr_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143tr.values = true := by
  decide +kernel
theorem c1143t_closed : every (GhostNGram.checkLocal c1143M c1143S 2) c1143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1143tl c1143tr (by decide +kernel) c1143tl_closed c1143tr_closed
noncomputable def c1143 : VerifiedNonhalting4 := ⟨c1143M,
  GhostNGram.check_neverHalts c1143M c1143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1143t_closed)⟩
noncomputable def c1144M : Machine 4 := unpackMachine4 22785893387
noncomputable def c1144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf033f0c0333cc00f03f000003c000303fc0
noncomputable def c1144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfccf23fc833303f4c320cc4c3d3cf4f32
noncomputable def c1144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1144tl c1144tr
noncomputable def c1144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1144t⟩
theorem c1144tl_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tl.values = true := by
  decide +kernel
theorem c1144tr_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144tr.values = true := by
  decide +kernel
theorem c1144t_closed : every (GhostNGram.checkLocal c1144M c1144S 1) c1144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1144tl c1144tr (by decide +kernel) c1144tl_closed c1144tr_closed
noncomputable def c1144 : VerifiedNonhalting4 := ⟨c1144M,
  GhostNGram.check_neverHalts c1144M c1144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1144t_closed)⟩
noncomputable def c1145M : Machine 4 := unpackMachine4 1109093387
noncomputable def c1145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccf0e00ccf323cf4c3230380f10330031f300000f003f000030c3d
noncomputable def c1145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1145t⟩
theorem c1145t_closed : every (GhostNGram.checkLocal c1145M c1145S 1) c1145t.values = true := by
  decide +kernel
noncomputable def c1145 : VerifiedNonhalting4 := ⟨c1145M,
  GhostNGram.check_neverHalts c1145M c1145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1145t_closed)⟩
noncomputable def c1146M : Machine 4 := unpackMachine4 1125093387
noncomputable def c1146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83333cc8f3d30c8c3e03c40cc00c7f000003c00f300c3d
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1146t⟩
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 1) c1146t.values = true := by
  decide +kernel
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 1134693387
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf43cc00c40f1f303fc00003c00fc000cc
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc333fccfcf330f8f3e3ff4c323ccbc33
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 1141093387
noncomputable def c1148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83333cc8f3d30c8c3e03c40cc00c7f000003c00f300c3d
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  decide +kernel
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 2433893387
noncomputable def c1149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0f20cccc3230f4f3d3cc80cc3030f0cfc00000f000300f300031
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1149t⟩
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  decide +kernel
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 4993893387
noncomputable def c1150tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc403313cc30f00c0cc3000cc0f30330c003300f0000000330000c3033cc0
noncomputable def c1150tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c3c0f00ccc0cf20f3c8300f30cc8303200cc8c33d0c0f4033d300c830f2
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1150t⟩
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tl.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tr.values = true := by
  decide +kernel
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 6273893387
noncomputable def c1151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0330cccf323cf4c3203c80313c300ccf300000f003f003030c3d
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1151t⟩
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 1) c1151t.values = true := by
  decide +kernel
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 8833893387
noncomputable def c1152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03c833330c8c3d3cf4f320330c0c3c33f000003c00f300031
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  decide +kernel
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 10113893387
noncomputable def c1153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03c833330c8c3d3cf4f320330c0c3c33f000003c00f300031
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  decide +kernel
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 12673893387
noncomputable def c1154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0330cccf323cf4c3203c80313c300ccf300000f003f003030c3d
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1154t⟩
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  decide +kernel
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 15233893387
noncomputable def c1155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc300cc3033c0c3c33f000303c000000c003c03cc0
noncomputable def c1155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc0f233c83333cf4c320cc403d30f4f32
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1155t⟩
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tl.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155tr.values = true := by
  decide +kernel
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 1) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 17793893387
noncomputable def c1156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c833330c8c3d3cf4f320330c0c3c33f000003c00f300031
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1156t⟩
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 1) c1156t.values = true := by
  decide +kernel
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 21633893387
noncomputable def c1157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c0c3c33f0c0303cc00003c00fc00c0c
noncomputable def c1157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccf20ccc03f30c8f320cc4c3d3cf40f2
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1157t⟩
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tl.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157tr.values = true := by
  decide +kernel
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 1) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 24193893387
noncomputable def c1158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f03c833330c8c3d3cf4f320330c0c3c33f000003c00f300031
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  decide +kernel
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 25473893387
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x313c300cc3333cc00003c00fc00c0c
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0ccc0f300fc0f23cf4c323cc83f2
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 1217893387
noncomputable def c1160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33cc8f3d30c833300c7fc00333f000003c00f300c3d
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1160t⟩
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 1) c1160t.values = true := by
  decide +kernel
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 1893447
noncomputable def c1161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f4c3203f0000f000031
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1161t⟩
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 1) c1161t.values = true := by
  decide +kernel
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 78693467
noncomputable def c1162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc3d30c8c0ec3f00310003c0003f3031
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1162t⟩
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 1) c1162t.values = true := by
  decide +kernel
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 142693467
noncomputable def c1163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cc3d30c8c0ec3f00310003c0003f3031
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1163t⟩
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 1) c1163t.values = true := by
  decide +kernel
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 206693467
noncomputable def c1164tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3cfcf0c3c3303cc0f0f3f000303c000000c003c030c0
noncomputable def c1164tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3cc7f3100f70310cc7cfcc3f0cfc00c7331
noncomputable def c1164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1164tll c1164tlr
noncomputable def c1164trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c8cf20cc8f32fcc803230c8f3d0cf733dfcf7c32
noncomputable def c1164trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f0c3c00c303cc0cf0efc3bc0e0038c0e0c38003
noncomputable def c1164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1164trl c1164trr
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1164t⟩
theorem c1164tll_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tll.values = true := by
  decide +kernel
theorem c1164tlr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tlr.values = true := by
  decide +kernel
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1164tll c1164tlr (by decide +kernel) c1164tll_closed c1164tlr_closed
theorem c1164trl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164trl.values = true := by
  decide +kernel
theorem c1164trr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164trr.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1164trl c1164trr (by decide +kernel) c1164trl_closed c1164trr_closed
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 270693467
noncomputable def c1165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00cc3d30c8c0ec3f00310003c0003f3031
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1165t⟩
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  decide +kernel
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 398693467
noncomputable def c1166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3103f0cfcf3f00c00000c00f003c3c
noncomputable def c1166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333c8c0ef038c3200f4c3df0f7c32
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1166t⟩
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tl.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166tr.values = true := by
  decide +kernel
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 1) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 462693467
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003303bc0e30c8c3df0f7c3230c7cfc00c40fc0003c0033f3c31
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 526693467
noncomputable def c1168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc3230380310003c0003f0c3d
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1168t⟩
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  decide +kernel
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 718693467
noncomputable def c1169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f30c03303cc03c03f000000c00f0000c0
noncomputable def c1169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc733133f3cfcfcf00fcc3f0031
noncomputable def c1169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1169tll c1169tlr
noncomputable def c1169trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8f3dfcf4c32f0f433d00f703d30f733d
noncomputable def c1169trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cff0ec0cf333303bc0efcc8cf2f3c8f0e
noncomputable def c1169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1169trl c1169trr
noncomputable def c1169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1169tl c1169tr
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1169t⟩
theorem c1169tll_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tll.values = true := by
  decide +kernel
theorem c1169tlr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tlr.values = true := by
  decide +kernel
theorem c1169tl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1169tll c1169tlr (by decide +kernel) c1169tll_closed c1169tlr_closed
theorem c1169trl_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169trl.values = true := by
  decide +kernel
theorem c1169trr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169trr.values = true := by
  decide +kernel
theorem c1169tr_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1169trl c1169trr (by decide +kernel) c1169trl_closed c1169trr_closed
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1169tl c1169tr (by decide +kernel) c1169tl_closed c1169tr_closed
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 782693467
noncomputable def c1170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef038c3230f7c3df0cb031f3f0031c3f0000f0000fc33f0c31
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1170t⟩
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  decide +kernel
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 846693467
noncomputable def c1171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc3d30c8c0ec3f00310003c0003f3031
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1171t⟩
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  decide +kernel
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 910693467
noncomputable def c1172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330ccc0ef0f4c32f03b031f3f0031c3f0000f0000fc33f0c3d
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1172t⟩
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  decide +kernel
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 1102693467
noncomputable def c1173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b03330c8c3df0f4c0e33c7cfc00c40fc0003c0033f3cf1
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1173t⟩
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 1) c1173t.values = true := by
  decide +kernel
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 1166693467
noncomputable def c1174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef038cf230cbc32f3c8c3df3f003103f0000f003c3c33f3c3d
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1174t⟩
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  decide +kernel
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 10270693467
noncomputable def c1175tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1522d5d7300038054e30000f4663900000639710000000000400054800010000014e5c4000000057794
noncomputable def c1175tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcc72e7400072e228100002a72e75334ea8cd604cd2000b5400548a9c9dc0152cc727700000002281
noncomputable def c1175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22736631244) c1175tll c1175tlr
noncomputable def c1175trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaa33098002d39748a000b8e5d22800033103822a66016ae94a99d19aba500002a30e08002800048a
noncomputable def c1175trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1518fc0548b5462f0152cd518bca99d1984f22a56016a978a95d19aa5e2a6601513c80005198817
noncomputable def c1175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013276766) c1175trl c1175trr
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671099813) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x331c1539466802d5198c72f4e5d9aa0b5400a9aa300010000), (unpackWindows 4 3 5 0x2a6602a40028000), c1175t⟩
theorem c1175tll_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tll.values = true := by
  decide +kernel
theorem c1175tlr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tlr.values = true := by
  decide +kernel
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22736631244) c1175tll c1175tlr (by decide +kernel) c1175tll_closed c1175tlr_closed
theorem c1175trl_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trl.values = true := by
  decide +kernel
theorem c1175trr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175trr.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013276766) c1175trl c1175trr (by decide +kernel) c1175trl_closed c1175trr_closed
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 2) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671099813) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 110693467
noncomputable def c1176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0f8c3230f7c3df0c8c31f3f003103f0000c003c0033f3c31
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1176t⟩
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  decide +kernel
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 174693467
noncomputable def c1177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc0330c8c3df0f4c3e00c4cfcf3f00fc0003c00c3f3031
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1177t⟩
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  decide +kernel
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 238693467
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3cfcf0c3c3303cc0f0f3f000303c000000c003c030c0
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3cc7f3100f70310cc7cfcc3f0cfc00c7331
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf2ccc8f32fccb03230c8f3d0cf733dfcf7c32
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f00cf03fc0cf3efcfbc3ec0f8c3eccf8c03
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 1) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 302693467
noncomputable def c1179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c003c00cc3ef0f4c32f0fb031f3f0031c3f0000f0000fc33f0c3d
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1179t⟩
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 1) c1179t.values = true := by
  decide +kernel
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 430693467
noncomputable def c1180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330fbc3e30c8c3df0f7c32f3f00fc33f0c3c0003c00f0f0031
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1180t⟩
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  decide +kernel
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 494693467
noncomputable def c1181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80310003c0003f0c3d
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1181t⟩
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  decide +kernel
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 558693467
noncomputable def c1182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230f80310003c0003f0c3d
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1182t⟩
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  decide +kernel
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 750693467
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f4c3230fbcfc00c40fc0003c0033f0c3d
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 814693467
noncomputable def c1184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc33f0cbc3d30c8c3ef0c7cfc00c40fc0003c0033f0c3d
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1184t⟩
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  decide +kernel
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 878693467
noncomputable def c1185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cfc32f0f4c3230fbcfc00c40fc0003c0033f0c3d
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1185t⟩
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 1) c1185t.values = true := by
  decide +kernel
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 942693467
noncomputable def c1186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f4c3230fbcfc00c40fc0003c0033f0c3d
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1186t⟩
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  decide +kernel
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 1070693467
noncomputable def c1187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f4c3230fbcfc00c40fc0003c0033f0c3d
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1187t⟩
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  decide +kernel
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 10302693467
noncomputable def c1188tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01578c000067971000000015de53fb480001000000000040005480001004ed200004000005797100
noncomputable def c1188tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4efe2ab3790054b33c9dc4cd22ab3793fbf8002dd4000f96679013348002dd44efe000b7500548abc9dc
noncomputable def c1188tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1029283392) c1188tlll c1188tllr
noncomputable def c1188tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1cb88a07fbf80575ec00000008a0533480575ec4cd2ccb37913bfb32cde4fefeccb37913bf80575ec
noncomputable def c1188tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a7600012280003330382000a000122b7fd8002ba50000ccf2e740028002ba59a76000ae940000aac382
noncomputable def c1188tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 11258781) c1188tlrl c1188tlrr
noncomputable def c1188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4380743618020) c1188tll c1188tlr
noncomputable def c1188trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a775667eca69d8055fb2dff60157ec8002b32cca6000b5e5d228002e79748a2a662ab3298a99b32cca6
noncomputable def c1188trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a6796653c8a9980554f22a6756653cb7f58002ade9a779667ecb7fde599fb29a56000ab780078002ade
noncomputable def c1188trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3847709368242) c1188trll c1188trlr
noncomputable def c1188trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfeff96659bd334e59966f4eff96659bd3bfd59966f0153966593d334d59966ffeff56659bc000005563f4efe01558bffbf805562f0001966605f7fd8aaccfe9a76ccb33fb7fdb32ccfe4cd201558bc054d59964f
noncomputable def c1188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2653629893886) c1188trl c1188trr
noncomputable def c1188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3847619609738) c1188tl c1188tr
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xccf055e6599ab339e5ebcb805566582ab00010000), (unpackWindows 9 3 5 0x7f7f4effbfee69d95334cd202a40028000), c1188t⟩
theorem c1188tlll_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tlll.values = true := by
  decide +kernel
theorem c1188tllr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tllr.values = true := by
  decide +kernel
theorem c1188tll_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1029283392) c1188tlll c1188tllr (by decide +kernel) c1188tlll_closed c1188tllr_closed
theorem c1188tlrl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tlrl.values = true := by
  decide +kernel
theorem c1188tlrr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tlrr.values = true := by
  decide +kernel
theorem c1188tlr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 11258781) c1188tlrl c1188tlrr (by decide +kernel) c1188tlrl_closed c1188tlrr_closed
theorem c1188tl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4380743618020) c1188tll c1188tlr (by decide +kernel) c1188tll_closed c1188tlr_closed
theorem c1188trll_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188trll.values = true := by
  decide +kernel
theorem c1188trlr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188trlr.values = true := by
  decide +kernel
theorem c1188trl_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3847709368242) c1188trll c1188trlr (by decide +kernel) c1188trll_closed c1188trlr_closed
theorem c1188trr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188trr.values = true := by
  decide +kernel
theorem c1188tr_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2653629893886) c1188trl c1188trr (by decide +kernel) c1188trl_closed c1188trr_closed
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 2) c1188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3847619609738) c1188tl c1188tr (by decide +kernel) c1188tl_closed c1188tr_closed
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 1281893487
noncomputable def c1189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0c8c0ff0f7c3130f4c3200c4cfcf3f3c00000300003f0c31
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1189t⟩
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  decide +kernel
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 2561893487
noncomputable def c1190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0c4c3d30cb0fc0003c0003f0031
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1190t⟩
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  decide +kernel
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 3905893487
noncomputable def c1191tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f3c3cf3030c0330303cfc033003c00c000003000f0000c0
noncomputable def c1191tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33313cc7c31c0c4c310cc4cfcf3f00fc3cf3f3cc3f0031
noncomputable def c1191tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1191tll c1191tlr
noncomputable def c1191trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323cc8c32fcf7032f0c833dccf4c3d00f703df0f4f3d
noncomputable def c1191trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3cc0f330fcc3f03fc033c0fcf2c3c8cf2300ff03
noncomputable def c1191tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1191trl c1191trr
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1191t⟩
theorem c1191tll_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tll.values = true := by
  decide +kernel
theorem c1191tlr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tlr.values = true := by
  decide +kernel
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1191tll c1191tlr (by decide +kernel) c1191tll_closed c1191tlr_closed
theorem c1191trl_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191trl.values = true := by
  decide +kernel
theorem c1191trr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191trr.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1191trl c1191trr (by decide +kernel) c1191trl_closed c1191trr_closed
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 1) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 3969893487
noncomputable def c1192tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333ccc0f0f03c3f3003cc0cf303fcc0fc30330c03c300f0000000330000c3000cc0
noncomputable def c1192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc4c03d000c4fcfcff3f3c0310f3f0ccfcf33f3c0fc003f0c0fc033f33cfc
noncomputable def c1192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c1192tll c1192tlr
noncomputable def c1192trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f2303cbc0f20c0cbf33d300cb3032cccf7c33d0ccf4033d0c0f7303d30cf4f33d
noncomputable def c1192trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f0cc3c300fcc03f330f3f30cf0c3fc30cf003f33c83cf2fc00ffcc3
noncomputable def c1192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c1192trl c1192trr
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1192t⟩
theorem c1192tll_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tll.values = true := by
  decide +kernel
theorem c1192tlr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tlr.values = true := by
  decide +kernel
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c1192tll c1192tlr (by decide +kernel) c1192tll_closed c1192tlr_closed
theorem c1192trl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trl.values = true := by
  decide +kernel
theorem c1192trr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trr.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c1192trl c1192trr (by decide +kernel) c1192trl_closed c1192trr_closed
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 4097893487
noncomputable def c1193tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf00fcf0f3cc030f0f3cc303f000303c000000c003c00cc0
noncomputable def c1193tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf733d30f403dc0f7c3d3cc4331ccc403133f3cfcc0c7f31
noncomputable def c1193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1193tll c1193tlr
noncomputable def c1193trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc03f3cb0f233c80033cc8332cccb032fcf403230c80f2
noncomputable def c1193trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f303fc0fcc3fcc3003c0c3cc0ff03c30f00f
noncomputable def c1193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1193trl c1193trr
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1193t⟩
theorem c1193tll_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tll.values = true := by
  decide +kernel
theorem c1193tlr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tlr.values = true := by
  decide +kernel
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1193tll c1193tlr (by decide +kernel) c1193tll_closed c1193tlr_closed
theorem c1193trl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193trl.values = true := by
  decide +kernel
theorem c1193trr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193trr.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1193trl c1193trr (by decide +kernel) c1193trl_closed c1193trr_closed
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
