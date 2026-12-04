import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c1214M : Machine 4 := unpackMachine4 2851909217
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc02000b0020f340cd33373cdc3c403103c4cf000c3c303fc000d
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cfcf0f0c30f0c00fc00f33e000cc3ecc08f020cf80c3
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 4131909217
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x20033430cd00f3430f0000c030303c0c000f1
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0030c03c30003c033e03c08003e0c0f80003
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 2) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 7971909217
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f34ff0ffc00f1fcc0cf000c3c300cc3cf0
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf3cf80c30c08c3e0cf83c3
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 15651909217
noncomputable def c1217tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff030c40f133c3cf000c0c30f0c0ff0
noncomputable def c1217tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02cf34fcdff37ccd03370cd33343cd
noncomputable def c1217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1217tll c1217tlr
noncomputable def c1217trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30f833eccf803ecc08f02fc0b03e
noncomputable def c1217trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0c03f03ff0c3000f003030c3c3
noncomputable def c1217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1217trl c1217trr
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1217t⟩
theorem c1217tll_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tll.values = true := by
  decide +kernel
theorem c1217tlr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tlr.values = true := by
  decide +kernel
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1217tll c1217tlr (by decide +kernel) c1217tll_closed c1217tlr_closed
theorem c1217trl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217trl.values = true := by
  decide +kernel
theorem c1217trr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217trr.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1217trl c1217trr (by decide +kernel) c1217trl_closed c1217trr_closed
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 16931909217
noncomputable def c1218t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3003fc0f020c0f8033e003c430cd000c0f0300c3c003cd
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1218t⟩
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 2) c1218t.values = true := by
  decide +kernel
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 419909217
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf3e030cc3e0f34fcd0c0833e
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 3043909217
noncomputable def c1220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc7331c0c4c31f0c4ff0ffc0cf000c3c30f3c0031
noncomputable def c1220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff340020f373cd3f340cd33370f1fcc40f10037ccd
noncomputable def c1220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1220tll c1220tlr
noncomputable def c1220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f833ef308fc2ff08f02fc08302300bc02cc08cc2
noncomputable def c1220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c3c3cf0f00fc00c0c33cfbf3e000f0c3
noncomputable def c1220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1220trl c1220trr
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1220t⟩
theorem c1220tll_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tll.values = true := by
  decide +kernel
theorem c1220tlr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tlr.values = true := by
  decide +kernel
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1220tll c1220tlr (by decide +kernel) c1220tll_closed c1220tlr_closed
theorem c1220trl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220trl.values = true := by
  decide +kernel
theorem c1220trr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220trr.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1220trl c1220trr (by decide +kernel) c1220trl_closed c1220trr_closed
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 4323909217
noncomputable def c1221tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33031000c700310c0c430f0000c030303c0c330f0
noncomputable def c1221tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc40f31c3cc4c331fc0c40331c0cc7c331
noncomputable def c1221tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1221tlll c1221tllr
noncomputable def c1221tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033700f100337ff310fcc73f313fcc400f1
noncomputable def c1221tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00b00020c008c3cdcc33403cdc0f37c3cd
noncomputable def c1221tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1221tlrl c1221tlrr
noncomputable def c1221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249649) c1221tll c1221tlr
noncomputable def c1221trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f02c3c08cf02f3c0bc30200c0b030230c080f02
noncomputable def c1221trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf0b33c23cf0b30c23fc0bff020c30833c2
noncomputable def c1221trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c1221trll c1221trlr
noncomputable def c1221trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf000c00033000cc33e0c0f8033ec0cfbc33e
noncomputable def c1221trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033cc00f3033cc3c3c030c03c3c0f0fc3c3
noncomputable def c1221trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c1221trrl c1221trrr
noncomputable def c1221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c1221trl c1221trr
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1221t⟩
theorem c1221tlll_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlll.values = true := by
  decide +kernel
theorem c1221tllr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tllr.values = true := by
  decide +kernel
theorem c1221tll_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1221tlll c1221tllr (by decide +kernel) c1221tlll_closed c1221tllr_closed
theorem c1221tlrl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlrl.values = true := by
  decide +kernel
theorem c1221tlrr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlrr.values = true := by
  decide +kernel
theorem c1221tlr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1221tlrl c1221tlrr (by decide +kernel) c1221tlrl_closed c1221tlrr_closed
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249649) c1221tll c1221tlr (by decide +kernel) c1221tll_closed c1221tlr_closed
theorem c1221trll_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trll.values = true := by
  decide +kernel
theorem c1221trlr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trlr.values = true := by
  decide +kernel
theorem c1221trl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c1221trll c1221trlr (by decide +kernel) c1221trll_closed c1221trlr_closed
theorem c1221trrl_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trrl.values = true := by
  decide +kernel
theorem c1221trrr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trrr.values = true := by
  decide +kernel
theorem c1221trr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c1221trrl c1221trrr (by decide +kernel) c1221trrl_closed c1221trrr_closed
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c1221trl c1221trr (by decide +kernel) c1221trl_closed c1221trr_closed
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 2) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 8163909217
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd33343313fc3ff003c7f3033c3c3000c0c303cc3cf0
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f030c3c3cc3cc3e0cf8cc23f343023f08f3e
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 15843909217
noncomputable def c1223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f3130c7c310cc7cf03fc3c3000c0c3033c3ff0
noncomputable def c1223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37ccd0f373cd03370cd03c70f13034ccd
noncomputable def c1223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1223tll c1223tlr
noncomputable def c1223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30f8fc2ff0803efc08cc20c0b3023c0bcc2
noncomputable def c1223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc3c3cf0f03fc00c0c3ccf8f3efcfb0c3
noncomputable def c1223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1223trl c1223trr
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1223t⟩
theorem c1223tll_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tll.values = true := by
  decide +kernel
theorem c1223tlr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tlr.values = true := by
  decide +kernel
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1223tll c1223tlr (by decide +kernel) c1223tll_closed c1223tlr_closed
theorem c1223trl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223trl.values = true := by
  decide +kernel
theorem c1223trr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223trr.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1223trl c1223trr (by decide +kernel) c1223trl_closed c1223trr_closed
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 17123909217
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c08c3cdf0f3730cd003c430cd00f34ff310fcc73f31cc3c000303c0c030f003cc7ff31
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03ffc3c3303fc03c330cfbc33e30f0f303efcf08303e0cf0b3f023fc0bff023cf08033e
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 2) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 20963909217
noncomputable def c1225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203c4ccd0f34ff000c3c3033c0331
noncomputable def c1225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fc0c33f08c3e0cf83c3
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1225t⟩
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  decide +kernel
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 611909217
noncomputable def c1226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c1226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3000c303030c33e3f3430230f8f3e
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1226t⟩
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  decide +kernel
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 739909257
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdc3c703103c700d3330ff03033c3000c0c3033c0fcc
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cf33ec0cf0f330fb3023c08c020f373cd0c0833e
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 739909277
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cd33343cd03340f1c3c70cd3330ff03033c3000c0c3033c0fcc
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf3f303cf3fe00cf0f3ccf8c3e0cf8f020c0b302c0fb0fe
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 739909457
noncomputable def c1229tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc3ff030f0cf000c0c30f0c3cf0
noncomputable def c1229tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf337c0df0c40f1c3c40cd
noncomputable def c1229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1229tll c1229tlr
noncomputable def c1229trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3c0bf0230f83023f37fcdf00b302
noncomputable def c1229trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf033ccf8f3efcf80f3
noncomputable def c1229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1229trl c1229trr
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1229t⟩
theorem c1229tll_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tll.values = true := by
  decide +kernel
theorem c1229tlr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tlr.values = true := by
  decide +kernel
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1229tll c1229tlr (by decide +kernel) c1229tll_closed c1229tlr_closed
theorem c1229trl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229trl.values = true := by
  decide +kernel
theorem c1229trr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229trr.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1229trl c1229trr (by decide +kernel) c1229trl_closed c1229trr_closed
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 739909477
noncomputable def c1230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3ff030f3c3c33c3cf000c0c30f0c0ff0
noncomputable def c1230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf3370f13ff3ffc03c40cd
noncomputable def c1230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1230tll c1230tlr
noncomputable def c1230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbf0230fbc3e0c0b3023f37fcdf008f02
noncomputable def c1230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcfffe3cfbf3ef3fb033
noncomputable def c1230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1230trl c1230trr
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1230t⟩
theorem c1230tll_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tll.values = true := by
  decide +kernel
theorem c1230tlr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tlr.values = true := by
  decide +kernel
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1230tll c1230tlr (by decide +kernel) c1230tll_closed c1230tlr_closed
theorem c1230trl_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230trl.values = true := by
  decide +kernel
theorem c1230trr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230trr.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1230trl c1230trr (by decide +kernel) c1230trl_closed c1230trr_closed
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 1) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 803909217
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f13034cf000c0c30f0c0ff0
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33e03cc03e0f34fcd0c08c3e
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 867909237
noncomputable def c1232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf033ff0003300c33c3cf000c3030f0c0ff0
noncomputable def c1232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370f133c7cf1cf33fccc333ccc0f300f1
noncomputable def c1232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1232tll c1232tlr
noncomputable def c1232trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f8f02fc08c3eff343020f373cd3f37302
noncomputable def c1232trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcccfeccf8f3efcf8ffe
noncomputable def c1232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1232trl c1232trr
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1232t⟩
theorem c1232tll_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tll.values = true := by
  decide +kernel
theorem c1232tlr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tlr.values = true := by
  decide +kernel
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1232tll c1232tlr (by decide +kernel) c1232tll_closed c1232tlr_closed
theorem c1232trl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232trl.values = true := by
  decide +kernel
theorem c1232trr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232trr.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1232trl c1232trr (by decide +kernel) c1232trl_closed c1232trr_closed
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 867909257
noncomputable def c1233tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccffc3c0cf333cf000c3c3033c0ff0
noncomputable def c1233tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf370cd03c70f1c034ccd
noncomputable def c1233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1233tll c1233tlr
noncomputable def c1233trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333efc08c3e0cfb302300bc020c08f02
noncomputable def c1233trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf033fcf8cfe3ff80f3
noncomputable def c1233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1233trl c1233trr
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1233t⟩
theorem c1233tll_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tll.values = true := by
  decide +kernel
theorem c1233tlr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tlr.values = true := by
  decide +kernel
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1233tll c1233tlr (by decide +kernel) c1233tll_closed c1233tlr_closed
theorem c1233trl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233trl.values = true := by
  decide +kernel
theorem c1233trr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233trr.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1233trl c1233trr (by decide +kernel) c1233trl_closed c1233trr_closed
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 867909277
noncomputable def c1234tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c1234tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cdff300f1c3c4ccd
noncomputable def c1234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c1234tll c1234tlr
noncomputable def c1234trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333e3cfb03e30f833ecc08f02c008c020c0bf02
noncomputable def c1234trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33ff8033c3f8cfecffb033
noncomputable def c1234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1234trl c1234trr
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1234t⟩
theorem c1234tll_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tll.values = true := by
  decide +kernel
theorem c1234tlr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tlr.values = true := by
  decide +kernel
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c1234tll c1234tlr (by decide +kernel) c1234tll_closed c1234tlr_closed
theorem c1234trl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234trl.values = true := by
  decide +kernel
theorem c1234trr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234trr.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1234trl c1234trr (by decide +kernel) c1234trl_closed c1234trr_closed
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 867909297
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300203c08c3cdcc33403cdf0f34f00c003c430f0000c0f030cc3c030cd
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f3f0fcfc033cc3f8c03300fccc33ef0cf8303ecfc08ff0200cf830fe
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 867909337
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cf333c0c0030c0c3c33cf03fc3f3000c3c3033c3ff0
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33cf8cfe3ff830230f83cd03c4ccd3f3433e
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 867909357
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1fc33ff0f033cccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f333f833e3cf8ffe00f8fcd0c08ccd3c340cd0f34c3e
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 867909377
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c0cf333fccf3c0ff000c3c3033c3ff0
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f330f833e0f34fcd0c08f3e
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 867909437
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf3f3ffc03c4ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcff3e33f8ffe30f833e3f37fcd0c08f3e
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 867909457
noncomputable def c1240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcffc3c3cf3f3cf000c3c3033c0ff0
noncomputable def c1240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f34ccd03c70f1f037ccd
noncomputable def c1240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1240tll c1240tlr
noncomputable def c1240trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333e30fbc3e0cf8f02f008302cc0bf02
noncomputable def c1240trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf033fcf8cfe3ff80f3
noncomputable def c1240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1240trl c1240trr
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1240t⟩
theorem c1240tll_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tll.values = true := by
  decide +kernel
theorem c1240tlr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tlr.values = true := by
  decide +kernel
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1240tll c1240tlr (by decide +kernel) c1240tll_closed c1240tlr_closed
theorem c1240trl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trl.values = true := by
  decide +kernel
theorem c1240trr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240trr.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1240trl c1240trr (by decide +kernel) c1240trl_closed c1240trr_closed
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 867909477
noncomputable def c1241tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcffc3c3cf3f3cf000c3c3033c0ff0
noncomputable def c1241tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023f37fcd30083cdc3c4ccdf3373cd
noncomputable def c1241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1241tll c1241tlr
noncomputable def c1241trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e0cfb33e3cf8c3ecc08f02fc0bc3e
noncomputable def c1241trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf0f30fcf033f3f8ffefff80f3
noncomputable def c1241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1241trl c1241trr
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1241t⟩
theorem c1241tll_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tll.values = true := by
  decide +kernel
theorem c1241tlr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tlr.values = true := by
  decide +kernel
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1241tll c1241tlr (by decide +kernel) c1241tll_closed c1241tlr_closed
theorem c1241trl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241trl.values = true := by
  decide +kernel
theorem c1241trr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241trr.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1241trl c1241trr (by decide +kernel) c1241trl_closed c1241trr_closed
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 867909497
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f02fc0080f02f0f3403cd30f3730020c334f03c003c430f0000c0f030cc3c330cd
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcfc3f3fc0ccc033f00cc03f30c3f8c33ef0cf8303e3fc0bff0200cfb30fe
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 867909537
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0fc0ff000c3c3033c3c3c
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f30c08c3e0fc4ccd0f3433e
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 867909557
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf3f3ffc03c4ff000c3c3033c3c3c
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03cc33e3f3430230f8cfe
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 867909577
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cfcfff0ff000c3c3033c3c3c
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffe03cc33e0f3430230f8cfe
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 3491909217
noncomputable def c1246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc303103c7cf000c3c3033c0ff0
noncomputable def c1246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023f37fcd30083cdc334ccdf3373cd
noncomputable def c1246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1246tll c1246tlr
noncomputable def c1246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ccf8f3efcf8c3ecc08f02fc0833e
noncomputable def c1246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3f3f0cc0f3c3cf3f3
noncomputable def c1246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1246trl c1246trr
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1246t⟩
theorem c1246tll_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tll.values = true := by
  decide +kernel
theorem c1246tlr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tlr.values = true := by
  decide +kernel
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1246tll c1246tlr (by decide +kernel) c1246tll_closed c1246tlr_closed
theorem c1246trl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246trl.values = true := by
  decide +kernel
theorem c1246trr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246trr.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1246trl c1246trr (by decide +kernel) c1246trl_closed c1246trr_closed
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 4771909217
noncomputable def c1247tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd003c700f13033430f0000c330303c0c330f0
noncomputable def c1247tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c0b330203c08c00200f3703cd30f343302
noncomputable def c1247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1247tll c1247tlr
noncomputable def c1247trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033c0cf8c33ec00cc303e0fc0b3f02300f8033e
noncomputable def c1247trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33f300f0c33f03f3fc0ccc0f300fccc3f3
noncomputable def c1247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1247trl c1247trr
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52994) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30ccc00), c1247t⟩
theorem c1247tll_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tll.values = true := by
  decide +kernel
theorem c1247tlr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tlr.values = true := by
  decide +kernel
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1247tll c1247tlr (by decide +kernel) c1247tll_closed c1247tlr_closed
theorem c1247trl_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247trl.values = true := by
  decide +kernel
theorem c1247trr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247trr.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1247trl c1247trr (by decide +kernel) c1247trl_closed c1247trr_closed
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 2) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52994) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 16291909217
noncomputable def c1248tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc3c3103c7cf000c3c3033c0ff0
noncomputable def c1248tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0bfcdf00b3cd3337ccd0f34fcd
noncomputable def c1248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1248tll c1248tlr
noncomputable def c1248trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ccf8f3efcfbc3e3c0bf0230f833e
noncomputable def c1248trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3f3f0cc0f3c3cf3f3
noncomputable def c1248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1248trl c1248trr
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1248t⟩
theorem c1248tll_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tll.values = true := by
  decide +kernel
theorem c1248tlr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tlr.values = true := by
  decide +kernel
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1248tll c1248tlr (by decide +kernel) c1248tll_closed c1248tlr_closed
theorem c1248trl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248trl.values = true := by
  decide +kernel
theorem c1248trr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248trr.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1248trl c1248trr (by decide +kernel) c1248trl_closed c1248trr_closed
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 1059909257
noncomputable def c1249tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff30ff0ffc3c0cf3c03f000c3c3033c33f0
noncomputable def c1249tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f3700dc334ccdcfc4ff103c70f10fc7ff1
noncomputable def c1249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1249tll c1249tlr
noncomputable def c1249trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33eccf8f02fc08c3ef0083023f37fcd300b302
noncomputable def c1249trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33ffbffefcf8cfef3fb033
noncomputable def c1249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1249trl c1249trr
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1249t⟩
theorem c1249tll_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tll.values = true := by
  decide +kernel
theorem c1249tlr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tlr.values = true := by
  decide +kernel
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1249tll c1249tlr (by decide +kernel) c1249tll_closed c1249tlr_closed
theorem c1249trl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249trl.values = true := by
  decide +kernel
theorem c1249trr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249trr.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1249trl c1249trr (by decide +kernel) c1249trl_closed c1249trr_closed
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 1059909277
noncomputable def c1250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0cf030ff00fc33f0ffc30f033c3c3000c0c3003c3cf0
noncomputable def c1250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd3fc7ff103370f10fc7fccf330fcc03c73f1
noncomputable def c1250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1250tll c1250tlr
noncomputable def c1250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33eccfb03e3c0bf0230fb0020c08fcd0f373cdff37302
noncomputable def c1250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf3f300cc0f3c3cf3fe3ff8cfefcfb0fef3fbffe
noncomputable def c1250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1250trl c1250trr
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1250t⟩
theorem c1250tll_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tll.values = true := by
  decide +kernel
theorem c1250tlr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tlr.values = true := by
  decide +kernel
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1250tll c1250tlr (by decide +kernel) c1250tll_closed c1250tlr_closed
theorem c1250trl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250trl.values = true := by
  decide +kernel
theorem c1250trr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250trr.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1250trl c1250trr (by decide +kernel) c1250trl_closed c1250trr_closed
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 1059909457
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd0fc7c0df0c7cfcfff00f1ffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0cc0f333f8f3efcf8ffef0f830230fbfcd0f34fcdf00833e
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 1059909477
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3337ccd03c7cfcfff03f1ffc03f03fc0cf000c3c30f3c3c3c
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0cc0f33ff8cfef3fbffe3cfbc3e0cf8302ff37c0230fbf3e
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 1123909257
noncomputable def c1253tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303103c7c0cf333fccf3c0ff000c3c3033c3ff0
noncomputable def c1253tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f3700dc334ccdcfc4ff133c7cf10fc7ff1
noncomputable def c1253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1253tll c1253tlr
noncomputable def c1253trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cf8f02fc08c3ef0083023f37fcd300b302
noncomputable def c1253trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcf03303cf0f3f3f8ffe3cfbf3e33fbffe
noncomputable def c1253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1253trl c1253trr
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1253t⟩
theorem c1253tll_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tll.values = true := by
  decide +kernel
theorem c1253tlr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tlr.values = true := by
  decide +kernel
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1253tll c1253tlr (by decide +kernel) c1253tll_closed c1253tlr_closed
theorem c1253trl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trl.values = true := by
  decide +kernel
theorem c1253trr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253trr.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1253trl c1253trr (by decide +kernel) c1253trl_closed c1253trr_closed
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 1123909277
noncomputable def c1254tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330fcc3033c0c3333cf03fc3c3000c0c3033c3ff0
noncomputable def c1254tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f340cdc334ccdcfc4ff103c70f10fc7ff1
noncomputable def c1254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1254tll c1254tlr
noncomputable def c1254trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf8f3ec0f8c3e0cfb3023c0b0023f37fcd0c0bf02
noncomputable def c1254trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3cfcc03303cf0f3cff8ffec3f8cfef3fbffe
noncomputable def c1254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1254trl c1254trr
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1254t⟩
theorem c1254tll_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tll.values = true := by
  decide +kernel
theorem c1254tlr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tlr.values = true := by
  decide +kernel
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1254tll c1254tlr (by decide +kernel) c1254tll_closed c1254tlr_closed
theorem c1254trl_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254trl.values = true := by
  decide +kernel
theorem c1254trr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254trr.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1254trl c1254trr (by decide +kernel) c1254trl_closed c1254trr_closed
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 1123909457
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33343f1f034cf1f0c40f1f3c7cfcffc3c3cf3c0030f0c0cf03fc3ffc
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0cc0f333f8f3efcf8ffef0f830230fbfcd0f34fcdf00833e
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 1123909477
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf34ccdf337cf103c4cf10fc7cfcffc3c3cf3c0030f0c0cf03fc3ffc
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0cc0f33ff8cfef3fbffe3cfbc3e0cf8302ff37c0230fbf3e
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 3747909217
noncomputable def c1257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f10034ff000c3c3033c0031
noncomputable def c1257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc20c0b3023c0b0020f373cd0008c02
noncomputable def c1257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1257tll c1257tlr
noncomputable def c1257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330cfb33e00ccfc233083c2cf08c3e
noncomputable def c1257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c00fc3cc3f3cfcf00f
noncomputable def c1257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1257trl c1257trr
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1257t⟩
theorem c1257tll_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tll.values = true := by
  decide +kernel
theorem c1257tlr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tlr.values = true := by
  decide +kernel
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1257tll c1257tlr (by decide +kernel) c1257tll_closed c1257tlr_closed
theorem c1257trl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257trl.values = true := by
  decide +kernel
theorem c1257trr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257trr.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1257trl c1257trr (by decide +kernel) c1257trl_closed c1257trr_closed
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 8867909217
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ff0ffc00f1fcc0cf000c3c300cc3cf0
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0f30fcc0cf30f833e3f343020f08f3e
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 12707909217
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3430203c4ccd0f37cf03fc3f3000c3c3033c3ff0
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0fcc00f0c3c0330ccc33e0f08c3e3cf80f3
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 16547909217
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34c0d0334ccd33c0ff000c0c30f0c00f1
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fcc3e0c083c200f833e
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 25507909217
noncomputable def c1261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0cf83c230f80f30f340f13334cf000c3c303fc0302
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1261t⟩
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  decide +kernel
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 1251909217
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30c08c3e0cf80f13334cf000c3c303fc03cd
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 36229217
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3e30f833e3f34ccd0f34302ffc3cf03fc3f3000c3c3033c00f1
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 100709217
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33e3cf830233343cd3f34c3e
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 5284709217
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x20c00830cd0003400cd00f34033103cc430f0000c0f030000c400f1
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f0030c03c30003c033e0000c33c203c0830c20c0f80c03
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 2 3 2 0xc0), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 7844709217
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd00c433103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c33e3cf80033308fc230083023c08c3e
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 9124709217
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd00c433103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c33e3cf80033308fc230083023c08c3e
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 10404709217
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd00c433103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f0cf8f3e000ccc23f083020008c023c08c3e
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 11684709217
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd00c433103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0c3c33e3cf80033308fc230083023c08c3e
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 14244709217
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf103340313fc3ff00cc7f3033c3c3000c0c303cc3cf0
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfcf3e30f833e000cf023308c020f34fcd0c08fc2
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 16804709217
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd00c433103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc33e3cf80033308fc230083023c08c3e
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 21924709217
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd00c433103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc33e3cf80033308fc230083023c08c3e
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 23204709217
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd00f3400f13ffc00f31033c433f03cfc030f0000c0f0300f3c03ff0
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c0f3f03cf83f3e0300c3fc20c0f80cc20ff340f020cf08033e
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 2) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 24484709217
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33343cd003433103c430dffc3cf03fc3f3000c3c3033c0031
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc0030cf8f3e030ccc23f083020008c023c08c3e
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 228709217
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff0ffc0cf000c3c30fcc3cf0
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33e3cf83020f34fcd0008c3e
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 2852709217
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c0f0300f0c00030c0f8033e0300c00020c33403cd003c400303c0c030f0000340f02
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 2) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 4132709217
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30203c0830cd00f3400020c3c000f1000c030303c0c000cd
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c00c300f0c000f0300c03030c0f8033e0000c0f03
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 2 3 2 0xc0), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 2) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 7972709217
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcdffc00f13334cf0f3c033000c3c30fcc0ff0
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3c3003c30f000c30330f833e3cf80c3
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 15652709217
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c00bf0020c334300d0033403cdfc0c430313c0c4f030000c030300c3c000f1
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0fc00ff0c0fc03c3000fcf03f03c0c0c0300c0c303e03c08003e00cf800c3
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 4 3 2 0xfcf0c0), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 16932709217
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3003fc0c030c0f8033e03c0c30cd00f3430f0000c0f030003c40f02
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 23332709217
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3430203c4ccd0f37cf03fc3f3000c3c3033c3ff0
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0f0c03f0cfc0030c0c33e0f08c3e3cf80c3
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 420709217
noncomputable def c1282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33e3cf83020f34fcd30f80f13fc3ff033c0030f0c3f30f3c0ccd
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  decide +kernel
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 1764709217
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff0ffc0031fcc0cf000c3c300cc3cf0
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33e3cf80030c08f020f34fcd3008c3e
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 8164709217
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff000c40f133c3cf000c3c30fcc0ff0
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cf8f3e000cf023f34c020c08c3e
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 22244709217
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff000c40f133c3cf000c3c30fcc0ff0
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cf8f3e000cf023f34c020c08c3e
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 23524709217
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f37ff000c40f133c3cf000c3c30fcc0ff0
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3e000c3030308c3e30083023c0833e
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 548709217
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ff0ffc0cf000c3c30fcc3cf0
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33e3cf83020f34fcd0008c3e
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 612709217
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33e3cf83020f34fcd30f80f13fc3ff033c0030f0c3f30f3c0ccd
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 740709217
noncomputable def c1289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c1289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f833e3cf8fcd0334ccd0f34302
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  decide +kernel
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 9764709217
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340f130c4f310037cf03fc3f3000c3c3033c3ff0
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f0cf8f3e00cfcc2ff08302000bc02fc08c3e
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 11044709217
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x334ccd3cc7ff030c40f1f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cf3e30f833e00cfcc2ff083023f37c02fc0803e
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 12324709217
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd30c4f3103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f3cf8033003ffc230fbf02f008302f30833e
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 14884709217
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd30c4f3103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc33e3cf8033f30bfc2f008302fc08c3e
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 17444709217
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33343cd30c4f3103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f3cfc33e3cf8033f30bfc2f008302fc08c3e
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 18724709217
noncomputable def c1295tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0f3f0fcfc3f0f0000c0f0300c3c033f0
noncomputable def c1295tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3403cd3cf3430cdfffc03f31003c7f0cd
noncomputable def c1295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1295tll c1295tlr
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfcf3f33ffccff3e03cf83f3e030cc033e3ff08303e03c083fcd3ff37ffcd3cf08f33e
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c1295t⟩
theorem c1295tll_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tll.values = true := by
  decide +kernel
theorem c1295tlr_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tlr.values = true := by
  decide +kernel
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1295tll c1295tlr (by decide +kernel) c1295tll_closed c1295tlr_closed
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 2) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 22564709217
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd30c4f3103c7cf03fc3f3000c3c3033c3ff0
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f0cf8f3e00cfcc2ff083023f37c02fc08c3e
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 25124709217
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cd3f340f130c4f313337cf03fc3f3000c3c3033c3ff0
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff00cc3f330fcc3e0cfbcc20c0bf02ff08f3e
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 2148709217
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ff0ffc00f1fcc0cf000c3c300cc3cf0
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cf8f3e00ccf023f34c020c08c3e
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 8548709217
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cf8f3e00ccf023f34c020c08c3e
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 22628709217
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cf8f3e00ccf023f34c020c08c3e
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 23908709217
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f34c0203c4ccd0f37cf03fc3f3000c3c3033c3ff0
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcf3e00cc3333f08c3e3c080c2330833e
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 25188709217
noncomputable def c1302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37ff003c4ccd33c3cf000c3c30fcc0ff0
noncomputable def c1302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cf803303ccc3e30083023c0833e
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  decide +kernel
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 3492709217
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1249b000006028126c00001809d81200001b5900014000378d4000000355e4525d80000a6e25d64e00000a0d4924800006c6400110000d5780000000000c00014d000003000000000031406049200001b19
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x97600005926f0097400d565ee04920001926f0097402a2819d24920001926f76048000649bc000055e1890300024355e746dd81b0000162a000140000343800000037911625d64000a88e897590000ce57
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 223839746) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x355e00354000a0000c0000), (unpackWindows 9 3 6 0x97600097497597604a0492492480009000140000), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 223839746) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 4772709217
noncomputable def c1304tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c0830cd00f37c0020c3c000f1000c330303c0c3c0cd
noncomputable def c1304tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf033f00f8303e00cf8cf023cc0bf30203c0bcf02
noncomputable def c1304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246530) c1304tll c1304tlr
noncomputable def c1304trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff333cccff3330fccffc33030cc3c333f0cc3333
noncomputable def c1304trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0f03cfc0fff03ff3f33c3cff0f33cfcff00f
noncomputable def c1304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c1304trl c1304trr
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fc300), (unpackWindows 5 3 2 0x3f3c3f00), c1304t⟩
theorem c1304tll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tll.values = true := by
  decide +kernel
theorem c1304tlr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlr.values = true := by
  decide +kernel
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246530) c1304tll c1304tlr (by decide +kernel) c1304tll_closed c1304tlr_closed
theorem c1304trl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trl.values = true := by
  decide +kernel
theorem c1304trr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trr.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c1304trl c1304trr (by decide +kernel) c1304trl_closed c1304trr_closed
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 16292709217
noncomputable def c1305tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc033f03cfc3f3f00c3c0f0f0000c0f030fc0c3f0f0
noncomputable def c1305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3433cd3cf37f3cd3c337f0cd003c7f00d0c33403cd
noncomputable def c1305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1305tll c1305tlr
noncomputable def c1305trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf8033e0ccf8f33e0c0f8f03e3ff37ffcd03c0bf03e
noncomputable def c1305trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffcfff3fc3fff3ff030cc3f330fcf8ff3effcf8f3f3
noncomputable def c1305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1305trl c1305trr
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1305t⟩
theorem c1305tll_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tll.values = true := by
  decide +kernel
theorem c1305tlr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tlr.values = true := by
  decide +kernel
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1305tll c1305tlr (by decide +kernel) c1305tll_closed c1305tlr_closed
theorem c1305trl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305trl.values = true := by
  decide +kernel
theorem c1305trr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305trr.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1305trl c1305trr (by decide +kernel) c1305trl_closed c1305trr_closed
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 22692709217
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff343020f34ccdf334fcdffc3cf03fc3f3000c3c3033c00f1
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3f3cccc33f0cff3e0cf8f3e00cff33
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 1060709237
noncomputable def c1307tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16d58e318d001571a1b09000780038d05b5601c6340abc0e3499800000000600055800018000014324600abc4634998
noncomputable def c1307tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x648ca0405bc6318d00000000ca04007c6318d02ade38c634005b8e318d05b5718c6340ab7c6318d0
noncomputable def c1307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2028148944) c1307tll c1307tlr
noncomputable def c1307trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4634302000b18c6974055c6936e1000038d0c080004631a3d2ada38c68b4ab6c631a2d000001c68f4055c631a3d
noncomputable def c1307trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11a1920cab68e345ce2adb18d1738002c634bae000b43256380000074796000118d1e58055c6347b6
noncomputable def c1307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1307trl c1307trr
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671103533) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46341c6918c47188071a1931a180018000), (unpackWindows 4 3 5 0x2ada02ac0028000), c1307t⟩
theorem c1307tll_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tll.values = true := by
  decide +kernel
theorem c1307tlr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tlr.values = true := by
  decide +kernel
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2028148944) c1307tll c1307tlr (by decide +kernel) c1307tll_closed c1307tlr_closed
theorem c1307trl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trl.values = true := by
  decide +kernel
theorem c1307trr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307trr.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1307trl c1307trr (by decide +kernel) c1307trl_closed c1307trr_closed
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671103533) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 1060709297
noncomputable def c1308tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf00c3c0f0f00f3c0ff30000c0f0303f0c000f0
noncomputable def c1308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33400f100fc4fc0c0ffc0fff03c030ff0c
noncomputable def c1308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1308tll c1308tlr
noncomputable def c1308trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf8303e0f0f83fcd00f3433cd03f340f02
noncomputable def c1308trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcfcf33f0fcc0c330c3f83cfef00cfcc33
noncomputable def c1308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1308trl c1308trr
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1308t⟩
theorem c1308tll_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tll.values = true := by
  decide +kernel
theorem c1308tlr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tlr.values = true := by
  decide +kernel
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1308tll c1308tlr (by decide +kernel) c1308tll_closed c1308tlr_closed
theorem c1308trl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trl.values = true := by
  decide +kernel
theorem c1308trr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trr.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1308trl c1308trr (by decide +kernel) c1308trl_closed c1308trr_closed
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 1060709337
noncomputable def c1309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0cfc30c0cffc000cf030cf0f3c3f3000c3c3003c0ff0
noncomputable def c1309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe00ccf3e30f833e33f83cd3f343f1ff300f13334302
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  decide +kernel
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 1060709357
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1f333fccf030ff0ffc3f0c33c3f3003c3c3000c0c303cc3cf0
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff80333cf8c3e0cf8cfe0c083cd3f340cd3034f0d333403e
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 1060709377
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccffc3c0cfc30cf0f3c3f3000c3c3003c0ff0
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00cc33e3cf8cfe3f343020fc4ccd0f34c3e
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 1060709437
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7f3cffc3c3cf3f0cf0f3c3f3000c3c3003c0ff0
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe00cff3e0cf8f3e33fbfcd0c083cd3337ccd3f34c3e
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 1060709537
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f03fcfcf3ff0f0f0cfc0fc0cf0f3c3f3000c3c3003c0ff0
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe00ccf3e30f833e33f83cd3f343f1fff00f13334302
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 1060709557
noncomputable def c1314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3ffcffc3c3cfcf0cf0f3c3f3000c3c3003c0ff0
noncomputable def c1314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00cc33e3cf8cfe3f343020fc4ccd0f34c3e
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1314t⟩
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  decide +kernel
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 1060709577
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3ffcffc3c3cfcf0cf0f3c3f3000c3c3003c0ff0
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe00cc33e3cf8cfe3f343020fc4ccd0f34c3e
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 1124709217
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc33e3cf83020f34fcd30f80f13fc3ff033c0030f0c3f30f3c0ccd
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 1188709217
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf3e00ccc3e3f34302030833e
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 1252709217
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3fc3ff003c4cf000c3c30fcc3cf0
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303cc33e3f3430230f8f3e
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 101189297
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33730cdf03c433f1fcfc730f0fc030f030000c300300c3c000f1
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fef000c033ef0cf8f0feffcc8303ef0f340f323fccb303e
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 165189297
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3430cdcc33733f1c03c433f1fcfc7f031c00c4f031cc3c000303c0c030f0fc03000f1
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0033c3fbf0fec0cf8303e00cfbc33e3fccb0f32f3ccbf032f0f34303203ccbff32
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
