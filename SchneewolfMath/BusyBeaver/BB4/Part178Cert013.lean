import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c1192M : Machine 4 := unpackMachine4 3052893537
noncomputable def c1192tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fc3ffc3303c3c0f0f3f0000c330303c0c00ff0
noncomputable def c1192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff00ffcf3ff333fccc3f003fcf0ff0f3fc
noncomputable def c1192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c1192tll c1192tlr
noncomputable def c1192trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0ff7c0fd0c3f7c03d3fff000f103fc4303d
noncomputable def c1192trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf0cf3cf3c3ffe0fff4303e0cff8f003
noncomputable def c1192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c1192trl c1192trr
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c1192t⟩
theorem c1192tll_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tll.values = true := by
  decide +kernel
theorem c1192tlr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tlr.values = true := by
  decide +kernel
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c1192tll c1192tlr (by decide +kernel) c1192tll_closed c1192tlr_closed
theorem c1192trl_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trl.values = true := by
  decide +kernel
theorem c1192trr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192trr.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c1192trl c1192trr (by decide +kernel) c1192trl_closed c1192trr_closed
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 2) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 15852893537
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fff00ffc0fff0f3fc00ff033fcfcff0f0fcfc0f030fc03fc000303c0c3f0303c0f3f0fc
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fffcf0ff3cffc3ffe0c0f833fe3c00ff3fd3c3f7f0fdfc0f400f103fc4303d0c3f7fffd
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 2) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 23532893597
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e0ffbc0303c4c3d00c3c30f0f0cfd
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 1) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 495461337
noncomputable def c1195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4303d3ccc4f0313f0c4ff313cf30f0cc3f330330c000c00c0c0fc30ffcc
noncomputable def c1195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc0cff033c00c303e0f0f8fc03fcfcbf0f2ff3cbf332fc0cbfc32ffccbfff2
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1195t⟩
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  decide +kernel
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 495461357
noncomputable def c1196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0fbf3d0cf4f3df0c8c3d33c7cf1f0c40303333ccc03c7c3d
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1196t⟩
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 1) c1196t.values = true := by
  decide +kernel
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 495461377
noncomputable def c1197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf7cf130f7c3df0c40f100c0cccf330cf1
noncomputable def c1197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc3f0f833efcf7c3230f8f3e
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1197t⟩
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  decide +kernel
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 495461557
noncomputable def c1198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f0c8c3e3ff7cfd0ff7ffdf0f40f130f7cfc00c0cfcf0c4cfd
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1198t⟩
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  decide +kernel
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 495469337
noncomputable def c1199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8c3d3cf4fcc00c030c33300f1
noncomputable def c1199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0ff03f30cf3ef3cbff230fbc03
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1199t⟩
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  decide +kernel
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 492933237
noncomputable def c1200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330f4c3e033003000300f1
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1200t⟩
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  decide +kernel
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 1772933257
noncomputable def c1201tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ae516c5a80ab900d16a0cae40345a80ab90000b980000000060000000d5714000116d5c532b90000b98
noncomputable def c1201tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x116c5ae005580d16b85e560345ae32b945b14342ae403450d32b900d14342ae516c50d000000d16b8
noncomputable def c1201tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3485707474592) c1201tlll c1201tllr
noncomputable def c1201tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd8b4a040000003281000068b4a04055c5b57645e5716c5ae005580d57645e560355d91795c5b5764
noncomputable def c1201tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcaf2d8b6ab4002b62daad2af2d8b6ab4abc9a2daad2af2001aab72bc8006aad000a68b6ab72bc9a2daad
noncomputable def c1201tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671115949) c1201tlrl c1201tlrr
noncomputable def c1201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23024309944) c1201tll c1201tlr
noncomputable def c1201trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5e56005f325795b62dcc90156005f3257959a2dcc95c9068b6315724362d8c5015668b7324055b62dcc9
noncomputable def c1201trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcadcd8b6354007362d8d52adcd8b6354ab71a2d8d52adc001a3572b700068d5001c68b63572b71a2d8d5
noncomputable def c1201trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879075029) c1201trll c1201trlr
noncomputable def c1201trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5e56d8b651d7959a2d9470156d8b651d79580069475e560000c0c0558006947015668b651f2bc80005decaf316c56d8abc80005de000b16c56d800280d15b62af203456db2bc80d15b62af316c56d80558000303
noncomputable def c1201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1201trl c1201trr
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1590211668165) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22d880d16c5a68b40030000), (unpackWindows 8 3 5 0xcaf255e72b915725e5602ac0028000), c1201t⟩
theorem c1201tlll_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tlll.values = true := by
  decide +kernel
theorem c1201tllr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tllr.values = true := by
  decide +kernel
theorem c1201tll_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3485707474592) c1201tlll c1201tllr (by decide +kernel) c1201tlll_closed c1201tllr_closed
theorem c1201tlrl_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tlrl.values = true := by
  decide +kernel
theorem c1201tlrr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tlrr.values = true := by
  decide +kernel
theorem c1201tlr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671115949) c1201tlrl c1201tlrr (by decide +kernel) c1201tlrl_closed c1201tlrr_closed
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23024309944) c1201tll c1201tlr (by decide +kernel) c1201tll_closed c1201tlr_closed
theorem c1201trll_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201trll.values = true := by
  decide +kernel
theorem c1201trlr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201trlr.values = true := by
  decide +kernel
theorem c1201trl_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879075029) c1201trll c1201trlr (by decide +kernel) c1201trll_closed c1201trlr_closed
theorem c1201trr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201trr.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1201trl c1201trr (by decide +kernel) c1201trl_closed c1201trr_closed
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1590211668165) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 14572933257
noncomputable def c1202tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xabacdb34342aea0dcda80002cdbdb2c000a0df6cb0aba8000d98000000006000004db118000000365c50abacdb36a0
noncomputable def c1202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1b9b62540001a6d2810000d9b625400000032810000034dae0002cdb36d8000a0dcdb600003623281
noncomputable def c1202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737261597748) c1202tll c1202tlr
noncomputable def c1202trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16cd9b67d4055801bed5001c001a794055b66ded55d50d9b67357546e6d9cd5d50006e734055ee6ded5
noncomputable def c1202trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x156001ab3c055b66dac70157b9b6b1c00280d35b6016c006e7d4002800058e000b36c56380558000303
noncomputable def c1202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24543418869) c1202trl c1202trr
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671116461) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1b06e736cc069cdb1dcdad9b40030000), (unpackWindows 4 3 5 0x2aea02ac0028000), c1202t⟩
theorem c1202tll_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tll.values = true := by
  decide +kernel
theorem c1202tlr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tlr.values = true := by
  decide +kernel
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737261597748) c1202tll c1202tlr (by decide +kernel) c1202tll_closed c1202tlr_closed
theorem c1202trl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202trl.values = true := by
  decide +kernel
theorem c1202trr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202trr.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24543418869) c1202trl c1202trr (by decide +kernel) c1202trl_closed c1202trr_closed
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671116461) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 14572933277
noncomputable def c1203tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccc0f30c0cc0033300ccf033300f0303c3f030000c0f030003c3c0f0
noncomputable def c1203tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f1ccfc4c3f100fc703f1f0fc7f3cc003c733ccf0f3033cc3cf3300f1
noncomputable def c1203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c1203tll c1203tlr
noncomputable def c1203trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303e003f8003e3c3f7f0fdc00fb303d0c3f7003dfcfc4003d0c0f730fd
noncomputable def c1203trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03f3c00c303fcc0fcf0fefc3f830fe303fbc0fecc3f83003
noncomputable def c1203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c1203trl c1203trr
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1203t⟩
theorem c1203tll_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tll.values = true := by
  decide +kernel
theorem c1203tlr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tlr.values = true := by
  decide +kernel
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c1203tll c1203tlr (by decide +kernel) c1203tll_closed c1203tlr_closed
theorem c1203trl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trl.values = true := by
  decide +kernel
theorem c1203trr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203trr.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c1203trl c1203trr (by decide +kernel) c1203trl_closed c1203trr_closed
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 1772933297
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0303c40300330c3d
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 8172933297
noncomputable def c1205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30fbc0303c40300330c3d
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1205t⟩
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  decide +kernel
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 492933337
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cc3e3cfbc0303c4c3d00c03300330f3d
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 493893357
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f433103c40cc00c000c0c30031
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cc3e3008f023308f3e
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 494693357
noncomputable def c1208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330f4cf230f833100c3c0c03300f1
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1208t⟩
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 1) c1208t.values = true := by
  decide +kernel
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 495493357
noncomputable def c1209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00ccf23fc8c3e0cc40f100c00cc0f30c3d
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1209t⟩
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  decide +kernel
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 493253377
noncomputable def c1210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030c08c3e03c40300330c3d
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1210t⟩
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  decide +kernel
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 493893377
noncomputable def c1211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cc3e3cfbc0330f4f3d00c00cc03c4302
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  decide +kernel
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 494213377
noncomputable def c1212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0fcc330f8f3ef00cf3d00080f100c00cc30f4302
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1212t⟩
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  decide +kernel
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 495653377
noncomputable def c1213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f30cc3e3cfbc0330f4f3d00c00cc03c4332
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1213t⟩
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  decide +kernel
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 495813377
noncomputable def c1214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30ffc3f00cc3e3cfbf0303c8f3d0cc80f100c00cc30f43f2
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1214t⟩
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  decide +kernel
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 493893397
noncomputable def c1215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30c303fc0c00330f8f3ef00cc0230f4f3d00c403000300cc03c4f02
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1215t⟩
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  decide +kernel
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 494693397
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf43cc00c40f1f3c3ff000c3c30fcc00cc
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c303fc0fcc330f8f3e3ff4c323ccbc03
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 495173397
noncomputable def c1217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc3f00cc3e3cf830330c8c3d3cf403100c00cc03c4f32
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1217t⟩
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  decide +kernel
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 495493397
noncomputable def c1218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc3f00cc3e3cf830330c8c3d3cf403100c00cc03c4f32
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1218t⟩
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  decide +kernel
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 492933437
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcfd30fbc3dfff00f130f4cfd
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 492933457
noncomputable def c1220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc0303c403003f0c3d
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1220t⟩
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  decide +kernel
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 492933477
noncomputable def c1221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc0303c403003f0c3d
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1221t⟩
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  decide +kernel
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 3052933537
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f4303d03ff000f103fc40ff03ffc003f0000c0f0f03cfc000fc
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c3ffe3c00cf0cf0fff4303ef0ff433fdf3ff433fe
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 2) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 4332933537
noncomputable def c1223tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x548293bb001533bceec12c88293ba88aa33bceea12c8cef3ba80000034de500004ef3794000000006000001a6f180000179bc6022a88293ba8
noncomputable def c1223tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9652779c5545579de714a9600149c5545549de71591552779c5000b79de69551500149c50001378ca0400280069a5000b49de69591500149c5
noncomputable def c1223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1223tll c1223tlr
noncomputable def c1223trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9652778ce545579de33991500148ce545549de33991552778ce000b79bd238a9600068ce2a5979de714002800048e000a69bd23951500148ce
noncomputable def c1223trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b233bcd57e2a8829355f4b220a4d57e2a8cef355f0152034d8fc054cef363f2a5979de33805480003034b22000286e2a88000a53
noncomputable def c1223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723723118798) c1223trl c1223trr
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723723119045) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f3bd27700293bcc14980d3bcde69bc0030000), (unpackWindows 8 3 5 0x4b231544a96322a545402a40028000), c1223t⟩
theorem c1223tll_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223tll.values = true := by
  decide +kernel
theorem c1223tlr_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223tlr.values = true := by
  decide +kernel
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1223tll c1223tlr (by decide +kernel) c1223tll_closed c1223tlr_closed
theorem c1223trl_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223trl.values = true := by
  decide +kernel
theorem c1223trr_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223trr.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723723118798) c1223trl c1223trr (by decide +kernel) c1223trl_closed c1223trr_closed
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 2) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723723119045) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 15852933537
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff103ff03ffc3fff0f0fc0cff00ff0000c003f0003f0f3fc
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c00cf0ffffff4303efc0f7f0fdfcff433fe
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 17132933537
noncomputable def c1225tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a5b6ae66b1ab6dab99ac000b6ae6690a96e6799ac6adb99e66b0000573379400000355e500001aaf18000000000600000666f18000013ccde50002e6799a4
noncomputable def c1225tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4de32810001578ca052d582d5cb45b560b572d000000032814b575ccf2d16d5d733cb44b573ccf2d16d5cf33cb401535ccf2d005482d5cb4
noncomputable def c1225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22765845684) c1225tll c1225tlr
noncomputable def c1225trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa9680068d66ada005a359ab6e6795ce2a5b6ae5739ab6dab95ce000b99bd2380029aaf48e2a5a005ab15ab68016ac5000a0001238a96e6795ce
noncomputable def c1225trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12d582d56e75b560b55b9d6d5cf336e74b575ccdb9d6d5d7336e701520355afd6d88000b5b4b620002c6c054cf336bf01535ccdafd2d5cf336e7
noncomputable def c1225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796803) c1225trl c1225trr
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671115941) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x16ae733c801605aa0356b99cf33355f99bc0030000), (unpackWindows 7 3 5 0xd5b4a96adab4b5602a40028000), c1225t⟩
theorem c1225tll_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tll.values = true := by
  decide +kernel
theorem c1225tlr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tlr.values = true := by
  decide +kernel
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22765845684) c1225tll c1225tlr (by decide +kernel) c1225tll_closed c1225tlr_closed
theorem c1225trl_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225trl.values = true := by
  decide +kernel
theorem c1225trr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225trr.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796803) c1225trl c1225trr (by decide +kernel) c1225trl_closed c1225trr_closed
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 2) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671115941) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 493093577
noncomputable def c1226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030f08c3e03c403003f0c3d
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  decide +kernel
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 493893577
noncomputable def c1227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3ff0fc0330f8f3efc0cc3d3cf40fc00c033003c43c2
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1227t⟩
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  decide +kernel
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 494213577
noncomputable def c1228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30ffc3f00cc3e3cfbf030c08f3d00080f100c00fc30f43c2
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1228t⟩
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  decide +kernel
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 494853577
noncomputable def c1229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cffd0fc8c3e03c4c3d00c00fc0ff0cfd
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1229t⟩
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  decide +kernel
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 495813577
noncomputable def c1230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030fc8c3e03c403003f0c3d
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1230t⟩
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  decide +kernel
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 493893597
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308c3d3cf433100c033c03f00f1
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc30f0ff0330f8f3ef00c0c3
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 495493597
noncomputable def c1232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c030f0ccf23fc8c3e0cc40f100c00fc0ff0c3d
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1232t⟩
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  decide +kernel
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 1772941297
noncomputable def c1233tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c6556d5cd331955b5734cc640355cd24e955b57342c6556d5cd24e900d57342c640355cd0b190000b98000000006024e90000b985c640002e6171900d5734
noncomputable def c1233tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c6556d5ab571955b56ad5c72001aa9731c8006aa593a556d5ab40028006aa593b2001aa9400000d569500006ab4a0400036ad281000156d5a54b1c8006aa5
noncomputable def c1233tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1233tlll c1233tllr
noncomputable def c1233tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8c966ab6b164ec9aadac5cc64dab56e40029aadac574966ab6b164e936ad5b92c64dab56e57191aad5b993a46ab56e4b191aad5b9cc646ab56e571936ad5b9
noncomputable def c1233tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8c9cdab7324058b6adcc95c72dab6b1731cb6adac5749cdab7326325b6adac593b2dab6b14002b6adac55c726ab6b1731c9aadac57496dab6b14b1cb6adac5
noncomputable def c1233tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763592628933) c1233tlrl c1233tlrr
noncomputable def c1233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3511494071981) c1233tll c1233tlr
noncomputable def c1233trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x76620355b9639880d56e58c9c0355b9405880d56e592e20355b940588017cc992e2005f325d270017cc97662dab7326398b6adcc98c9c005f325d2700d56e5
noncomputable def c1233trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x749756d62da325d5b58b6749603562da32580d58b6000b56d62da398d5b56e5000a000123a4b8d5b56e58c9d56d5b94058d5b56e5766356d5b9400280d58b6
noncomputable def c1233trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2003423680229) c1233trll c1233trlr
noncomputable def c1233trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8c9c001a55c058800695776520000c0e3948000303749c001a55cb1c80004de5c72000137b31cd5b58b62c7356d62d971cd5b58b693b200013780548000303
noncomputable def c1233trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7662dab655e398b6ad9578c9cdab655c058b6ad95792e2dab655dd989aad9578e626ab655c0589aad957749c6ab655e3271aad95792e26ab655dd2736ad957
noncomputable def c1233trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523427531095) c1233trrl c1233trrr
noncomputable def c1233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2537476020406) c1233trl c1233trr
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523484839113) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ada80d56d5a6ab40030000), (unpackWindows 18 3 5 0x331cae392c7327673192e322c65274a398bb3192e202c63273a4e8c96e92c0028000), c1233t⟩
theorem c1233tlll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlll.values = true := by
  decide +kernel
theorem c1233tllr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tllr.values = true := by
  decide +kernel
theorem c1233tll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1233tlll c1233tllr (by decide +kernel) c1233tlll_closed c1233tllr_closed
theorem c1233tlrl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlrl.values = true := by
  decide +kernel
theorem c1233tlrr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlrr.values = true := by
  decide +kernel
theorem c1233tlr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763592628933) c1233tlrl c1233tlrr (by decide +kernel) c1233tlrl_closed c1233tlrr_closed
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3511494071981) c1233tll c1233tlr (by decide +kernel) c1233tll_closed c1233tlr_closed
theorem c1233trll_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trll.values = true := by
  decide +kernel
theorem c1233trlr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trlr.values = true := by
  decide +kernel
theorem c1233trl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2003423680229) c1233trll c1233trlr (by decide +kernel) c1233trll_closed c1233trlr_closed
theorem c1233trrl_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trrl.values = true := by
  decide +kernel
theorem c1233trrr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trrr.values = true := by
  decide +kernel
theorem c1233trr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523427531095) c1233trrl c1233trrr (by decide +kernel) c1233trrl_closed c1233trrr_closed
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2537476020406) c1233trl c1233trr (by decide +kernel) c1233trl_closed c1233trr_closed
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 2) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523484839113) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 1772941397
noncomputable def c1234tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c730cc3333ccc3c33f000c3030ccc300c
noncomputable def c1234tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3dfcf40fd00f4c3d0fc4ff1ffc7c3d
noncomputable def c1234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1234tll c1234tlr
noncomputable def c1234trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffbf3e33fbcfe30fbc3e0ff4ffdfff4f3e
noncomputable def c1234trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffc0fcc3300fc033c0ffc3
noncomputable def c1234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1234trl c1234trr
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1234t⟩
theorem c1234tll_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tll.values = true := by
  decide +kernel
theorem c1234tlr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tlr.values = true := by
  decide +kernel
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1234tll c1234tlr (by decide +kernel) c1234tll_closed c1234tlr_closed
theorem c1234trl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234trl.values = true := by
  decide +kernel
theorem c1234trr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234trr.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1234trl c1234trr (by decide +kernel) c1234trl_closed c1234trr_closed
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 1772941457
noncomputable def c1235tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5db7695000a001ae9400036ed2810000000ca040001aed2810000035da5773a00d77b42ce976dded373a0000c9800000000600b3a0000c982ce8035ded373a5db77b4
noncomputable def c1235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x599a2bdd19ee668af744b3db6edbcddcf66bb6f34002b6edbcddcf6dbb6f3773a5db15bd000a6bb6f3773a00d15bddcf6001ae94b3a00d15bd2ce976c56f4b3d9aedbcd
noncomputable def c1235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 772423052197) c1235tll c1235tlr
noncomputable def c1235trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb3d80d19aedcf603466ba7b9ddb76ed9ee6035dbb4059ddb76ed000a000123a7479aed8dd9d1edbb63767b98019dd19ee6d8af7440598019dd19d1e001a37405980d76ed
noncomputable def c1235trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x599aeda5f0166dbb697e7b9b6eda479ee6001a91e7b99aeda470166001a97f73d80004e601520000c0c002ddb79b6dcf776c66b800280d79b62cf6000139a7b48000303
noncomputable def c1235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 772521269678) c1235trl c1235trr
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24081776081) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbb6e035eed880d16dda6bb40030000), (unpackWindows 8 3 5 0xdcf659ef73a16749ee602cc0028000), c1235t⟩
theorem c1235tll_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tll.values = true := by
  decide +kernel
theorem c1235tlr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tlr.values = true := by
  decide +kernel
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 772423052197) c1235tll c1235tlr (by decide +kernel) c1235tll_closed c1235tlr_closed
theorem c1235trl_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235trl.values = true := by
  decide +kernel
theorem c1235trr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235trr.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 772521269678) c1235trl c1235trr (by decide +kernel) c1235trl_closed c1235trr_closed
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24081776081) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 1772941597
noncomputable def c1236tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c1236tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3dfcf40fd30f7c3d0fc4ff1ffc433d
noncomputable def c1236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1236tll c1236tlr
noncomputable def c1236trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffbf3e33fbcfe30fbc3e0ff4ffdfff4f3e
noncomputable def c1236trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccff30cfc3f00ff03330ffc3
noncomputable def c1236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1236trl c1236trr
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1236t⟩
theorem c1236tll_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tll.values = true := by
  decide +kernel
theorem c1236tlr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tlr.values = true := by
  decide +kernel
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1236tll c1236tlr (by decide +kernel) c1236tll_closed c1236tlr_closed
theorem c1236trl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236trl.values = true := by
  decide +kernel
theorem c1236trr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236trr.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1236trl c1236trr (by decide +kernel) c1236trl_closed c1236trr_closed
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 3053101217
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f7c3d03f703d3fc7ff130f43f133c7cf103c4030c0c3031c3c73f1
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33fffef3f8ffef00fc3e3008c3e3ff7cfd0ff73fdfff4cfe
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 3054701217
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f7c3d03f703d3fc7ff130f43f133c7cf103c4030f0c3031c3c73f1
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33fffef3f8ffef00fc3e30c8c3e3ff7cfd0ff73fdfff4cfe
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 4333101217
noncomputable def c1239tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf100c00f1c3c7cf1
noncomputable def c1239tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdc0f4c3df0f70fd
noncomputable def c1239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1239tll c1239tlr
noncomputable def c1239trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fec3f8cfef3f8c3efff7002c0fbc3e
noncomputable def c1239trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0ffff8c03f00fc0f
noncomputable def c1239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1239trl c1239trr
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1239t⟩
theorem c1239tll_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tll.values = true := by
  decide +kernel
theorem c1239tlr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tlr.values = true := by
  decide +kernel
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1239tll c1239tlr (by decide +kernel) c1239tll_closed c1239tlr_closed
theorem c1239trl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239trl.values = true := by
  decide +kernel
theorem c1239trr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239trr.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1239trl c1239trr (by decide +kernel) c1239trl_closed c1239trr_closed
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 4334701217
noncomputable def c1240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c4cf100c0c3003c7cf1
noncomputable def c1240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdc0f4c3df0f70fd
noncomputable def c1240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1240tll c1240tlr
noncomputable def c1240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fec3f8cfef3f8c3efff7032c0fbc3e
noncomputable def c1240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0ffff8c03f00fc0f
noncomputable def c1240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1240trl c1240trr
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1240t⟩
theorem c1240tll_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tll.values = true := by
  decide +kernel
theorem c1240tlr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tlr.values = true := by
  decide +kernel
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1240tll c1240tlr (by decide +kernel) c1240tll_closed c1240tlr_closed
theorem c1240trl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trl.values = true := by
  decide +kernel
theorem c1240trr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trr.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1240trl c1240trr (by decide +kernel) c1240trl_closed c1240trr_closed
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 5613101217
noncomputable def c1241tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc40f1c3c4cf1c0c4c3100c303000c7c31
noncomputable def c1241tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fdf0f40fd3fc7ff130f70fd
noncomputable def c1241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1241tll c1241tlr
noncomputable def c1241trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfe3ffbffe30fbc3efff4c02f008cfe
noncomputable def c1241trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3f3cff03c0cff00c00fc03f0cf
noncomputable def c1241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1241trl c1241trr
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1241t⟩
theorem c1241tll_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tll.values = true := by
  decide +kernel
theorem c1241tlr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tlr.values = true := by
  decide +kernel
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1241tll c1241tlr (by decide +kernel) c1241tll_closed c1241tlr_closed
theorem c1241trl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241trl.values = true := by
  decide +kernel
theorem c1241trr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241trr.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1241trl c1241trr (by decide +kernel) c1241trl_closed c1241trr_closed
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 5614701217
noncomputable def c1242tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f1c0c4c3100c3c3000c7c31
noncomputable def c1242tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdffc4c3df0f70fd
noncomputable def c1242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1242tll c1242tlr
noncomputable def c1242trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00cffefff800330f8cfefff4c32f0cbcfe
noncomputable def c1242trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cfcf3c0cf003f00ff03f0cf
noncomputable def c1242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1242trl c1242trr
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1242t⟩
theorem c1242tll_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tll.values = true := by
  decide +kernel
theorem c1242tlr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tlr.values = true := by
  decide +kernel
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1242tll c1242tlr (by decide +kernel) c1242tll_closed c1242tlr_closed
theorem c1242trl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242trl.values = true := by
  decide +kernel
theorem c1242trr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242trr.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1242trl c1242trr (by decide +kernel) c1242trl_closed c1242trr_closed
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 8172941357
noncomputable def c1243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03c0fd30f8cfe0fc403d00c0c0c03c4c3d
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1243t⟩
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  decide +kernel
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 8172941377
noncomputable def c1244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f03ccfe00f8c3e300c03d30f40f100c0c0c0fc40fd
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  decide +kernel
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 8172941397
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03cc3e33fbc030fc4c3d00c0c0c03c40fd
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 8172941597
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3d3cf40f100c033030f03f1
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0ffc3ff033cf8cfef00fcc3
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 12013101217
noncomputable def c1247tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc40f133c7cf1c3c33f000c3030ccc0031
noncomputable def c1247tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdfcf40fd30f7c3d3cf4cfd
noncomputable def c1247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1247tll c1247tlr
noncomputable def c1247trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfe3ffbffe3cfbf3e3c08c3ef0f8cfe
noncomputable def c1247trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0ffc0fcc3ff0fc0f
noncomputable def c1247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c1247trl c1247trr
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1247t⟩
theorem c1247tll_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tll.values = true := by
  decide +kernel
theorem c1247tlr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tlr.values = true := by
  decide +kernel
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1247tll c1247tlr (by decide +kernel) c1247tll_closed c1247tlr_closed
theorem c1247trl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247trl.values = true := by
  decide +kernel
theorem c1247trr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247trr.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c1247trl c1247trr (by decide +kernel) c1247trl_closed c1247trr_closed
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 12014701217
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8ffd30c8cfd3cf40fd0ff43f100c40f1f3c0030f0c3f30ffc0c3d
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccff03c00f303cf0ff30fc03fc0cffe3cf8cfe000ffc3
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 14572941257
noncomputable def c1249tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x365e540003fb979500006cbca05b5b801b8740000000ca04000772f2816d6fdcbe1d1b5b9b2f8742d6fdcbe1d1b5b8000d9800000000600b5b8000d982d6e6cbe1d0b5b801b874
noncomputable def c1249tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d6e6ccdb05b5b9b336c12d6e0025b06b783fb99bdade1bee66f5b5b80096c16d6fbee5ed5b5bbfb97b52d6fbee5ed5b5b80d97b5000a001b2b4b5b80d97b52d6efee5ed6b7800d99bd
noncomputable def c1249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117151637) c1249tll c1249tlr
noncomputable def c1249trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xade000013b4002800058e016a006fb7405af72feddbb6bdcbfb76eda801bedd016a6cbfb74002837dcd5adda0df7354002e5fdcd56d6fdccdb06b768006cd5addb97f7356eda9b2fedd
noncomputable def c1249trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16a0df6f9eeda837dbe7016b97f6f9c05a8006be7bb6a001af9eedae5fdbe701560000c0eb76bfb9aceaddbbee6b38002efb9abe000a0366af8002bfb9abeadda0366b3aeda8000303
noncomputable def c1249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986747103910) c1249trl c1249trr
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780601079489) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1bee5fd0037bee5fdc80d9ee5e6cbc0030000), (unpackWindows 7 3 5 0xdadcb5bddb5016b5bb40028000), c1249t⟩
theorem c1249tll_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tll.values = true := by
  decide +kernel
theorem c1249tlr_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tlr.values = true := by
  decide +kernel
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117151637) c1249tll c1249tlr (by decide +kernel) c1249tll_closed c1249tlr_closed
theorem c1249trl_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249trl.values = true := by
  decide +kernel
theorem c1249trr_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249trr.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986747103910) c1249trl c1249trr (by decide +kernel) c1249trl_closed c1249trr_closed
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 2) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780601079489) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 14572941457
noncomputable def c1250tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x772f2812d6e006e3d0000000328100006cbca04b5ba66d8f400000000600b5b8000d982d6e04b63d0b5bce6d8f4
noncomputable def c1250tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb5b81336c5ade299ce6d6b78ce739b52d6e0025b16b7880099b50000dee5e540006fb9795000a001b2b6b7881339b5
noncomputable def c1250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890773) c1250tll c1250tlr
noncomputable def c1250trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7880004ed016a99b7b7405ace6dedd016a006fb74002837dcd52d6f39cdb14002a5bdcd5000b36f735405a812dedd
noncomputable def c1250trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16a0df6f9c05aa5bdbe7016b36f6f9c0558000303000a0366af8002b7b9abe000bbee6af805a8006be7
noncomputable def c1250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1250trl c1250trr
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780516406981) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x6fb36f52de801bdf72dee406cce734ce604ce736a66d025a00240030000), (unpackWindows 4 3 5 0x2d6e02d40028000), c1250t⟩
theorem c1250tll_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tll.values = true := by
  decide +kernel
theorem c1250tlr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tlr.values = true := by
  decide +kernel
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890773) c1250tll c1250tlr (by decide +kernel) c1250tll_closed c1250tlr_closed
theorem c1250trl_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trl.values = true := by
  decide +kernel
theorem c1250trr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250trr.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1250trl c1250trr (by decide +kernel) c1250trl_closed c1250trr_closed
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 2) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780516406981) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 14572941477
noncomputable def c1251tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6ab4a0400066ad2812c66005df91f1980177e40000000ca05f199aab7e42c679aadf91f198000b9800000000600b198000b982c666aadf91f19e6ab7e4
noncomputable def c1251tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f19df355bd000b55e6b14b19af355bd7c66bcd56f4b19df355bd8cde001aa94b1980d55bd0000bcd5a540005f35695000a001aa95f1980d55bd
noncomputable def c1251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874133) c1251tll c1251tlr
noncomputable def c1251trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8cdebcd62ba337df358ae9be2005f334002800048e8cde03562b8058e6abccd9be39aaf3340589aabccd000a0be6b1633782f9ac59be26aaf3340588017ccd
noncomputable def c1251trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5882f99d79be20be675e6f880069d7016355e675e6f8d5799d701520000c0e6f48000303000abcd62d8002df358b68cde000137805880069d7
noncomputable def c1251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671963318) c1251trl c1251trr
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420169480901) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x17cd579002f7cd579a80d5cd566aac0030000), (unpackWindows 7 3 5 0xf8ccb19cdf1016319bc0028000), c1251t⟩
theorem c1251tll_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tll.values = true := by
  decide +kernel
theorem c1251tlr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tlr.values = true := by
  decide +kernel
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874133) c1251tll c1251tlr (by decide +kernel) c1251tll_closed c1251tlr_closed
theorem c1251trl_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trl.values = true := by
  decide +kernel
theorem c1251trr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251trr.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671963318) c1251trl c1251trr (by decide +kernel) c1251trl_closed c1251trr_closed
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 2) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420169480901) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 15853101217
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f4cf1f3c7c3100c303003c43f1
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffef00fc3f30fbc3e3ff7ffdf008cfe
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 15854701217
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfd03c43f100c3c30f0c4c3d
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc03f0ffcff30f8cfe3ff7ffdf0c8ffe
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 17133101217
noncomputable def c1254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fdf0f40fd33f7cf10fc40f100c303033c4c3d
noncomputable def c1254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffffffbc03f0fccfef3f8c3efff7c02f0f8ffe
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1254t⟩
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  decide +kernel
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 17134701217
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff40fd33f7cfd0fc4c3d00c3c3003c7c3d
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef00fc3f33fbcfef0c8c3ef0f8ffe
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 20972941357
noncomputable def c1256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffcc3f0ffc033cf8cfefc0c0fd0cf4f3d0fc403033300f130f4c3e
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1256t⟩
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  decide +kernel
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 20972941377
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0cf4f3d03f43f100c0ccc03c4c3d
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffcc3f0fff033cf8cfef00ccc3
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 20972941397
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3d3cf40f100c00f033303f1
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f0cfff033cf8cfef00fcc3
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 20972941597
noncomputable def c1259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0fffc0333f8ffef0fc0fd0fc4c3d3ff00300fc0cfc03c4c3e
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  decide +kernel
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 1772949217
noncomputable def c1260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f33fbc3e03fbcfef0f7cf130f40f100c303033c4c3e
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1260t⟩
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  decide +kernel
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 3053109217
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c7cf130f40f100c3030c0c70f1
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3fbc03303f0fe30fbc3e03f8cfe
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 4333109217
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3fbc0330f700200c00f1c3c4c3e
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 4333909217
noncomputable def c1263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3302c308f3d03f70023cc00f100c0c300cc0c3d
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3fcc3ff0cc0f03fbc03cf08c3e3cfbf03
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 5613109217
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c7cf130f7c3100c303030c40f1
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc00fc03303ccfe30fbc3e03fbcfe
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 5614709217
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3e30cbc3233f4c3df0f7cfd03c4c31f0c403100c3c30c0c70f1
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc03f003f00cc0ffffb3fe3ffbcfec3f8cfe0ff8003
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 8172949237
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fef00cc3d00c000c03c4c3e
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 8172949337
noncomputable def c1267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fef00cc3d00c000c03c4c3e
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  decide +kernel
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 8172949537
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e3cf8c3d03c43f13cf4c3c3cf03f000c00f000f00fc
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fcc3ff0fc0333f8ffefc0cc0f
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 8172949557
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fef00cc3d00c003c03c4c3e
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 9453909217
noncomputable def c1270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0ff30cc0ff00cf3e03fbf030308c3d3cf40f100c033000f4c3e
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1270t⟩
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  decide +kernel
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 9455509217
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3e03f8f3d03c8c3e0fc403d00c03f003c4c3d
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0ff30ffc33ffbc03fc0cc0f
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 10733909217
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3cf40c200f803d00c033003c4c3d
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fcc3303cf0303f8c03f00ff03
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 10735509217
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe33f8c3e03c803e3cf803d30f40f100c03f00fc4f3d
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fcc3ff0cf03300fc03fc0cc0f
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 12013109217
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02f3c4c3df0f40f100c303000c4cf1
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303fcfef0f80fe33f8003
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 12014709217
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc8c3e3ff4f3d33f4c3203c7ff000c7f3000c3c30f3c0c3d
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c30f003cc0f3c3ff03f30c00303f83fef00ffc3
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 14572949237
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4c3e30f7c3d33f40f133c7c3000c3030f033cf1
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3f0ff8ffe03f8cfef3fbffe
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 14572949337
noncomputable def c1277t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fccff0ff8c3e03fbc0330f7c0c03c400c00c3c303030cfd
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1277t⟩
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  decide +kernel
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 14572949357
noncomputable def c1278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fef00cc3d33f7c0c00c3c3003c4c3e
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1278t⟩
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  decide +kernel
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 14572949377
noncomputable def c1279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fef00cc3d33f7c0c00c3c3003c4c3e
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1279t⟩
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  decide +kernel
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 14572949397
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fef00cc3d33f7c0c00c3c3003c4c3e
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 14572949437
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f8cfdf3f4c3e03c4c3d00c3c30f0f3c3d
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc03
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 14572949497
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f8cfdf3f4c3e03c4c3d00c3c30f0f3c3d
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc03
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 14572949537
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd0fc7ffc03c4c3d0ff0cfcf3f03f000c3c30f0f0ffc
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcfffff83fe3ff8cfe30f80fef3fbc03
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 14572949557
noncomputable def c1284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fef00cc3d33f7c3c00c3c3003c4c3e
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  decide +kernel
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 14572949577
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f8cfdf3f4c3e03c4c3d00c3c30f0f3c3d
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc03
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 14572949597
noncomputable def c1286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fccff03f83fef00cc3d33f7c3c00c3c3003c4c3e
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  decide +kernel
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 15853109217
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7cf130f40f100c3030f0c4cf1
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0330fccfe30fbc3e03fbcfe
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 15854709217
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8cfdf3f7c3203c4c3d00c3c30f0c7c3d
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3ffbffe33fbcfe0ffbc03
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 17133109217
noncomputable def c1289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fccfef0f80fef3fbc0230f7c3d33c4030c0c00f1f3c4c3e
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1289t⟩
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  decide +kernel
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 17134709217
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbcfdf0c8c3e30f7c3d00c3c3003c4cfd
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3ffbffe33fbcfe0ffbc03
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 18412949217
noncomputable def c1291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03fbc0330f403003c4c3e
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  decide +kernel
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 20972949237
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f30f80fef00c0f100c000c0330c3d
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
