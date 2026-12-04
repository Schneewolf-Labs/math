import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1192M : Machine 4 := unpackMachine4 18627175397
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4cfdff303cc3f300f13330ff0f030cf000c3c300fc3ccc
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffff330fc33f0fcccf3f3cfc330ff43f20cccff3
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 18627183397
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfd03c43f1f3f7ccc3f33c0c00c3c303333fcc
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30ffc3f0cfc3f33fcccf30fcbc33f3cfff3
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 707063437
noncomputable def c1194t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfcfc0f23c337f0cd00fc800f10cff300313c3f00030fc0c3f03cfc3f3c00d
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1194t⟩
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  decide +kernel
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 713471437
noncomputable def c1195t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf3f3fcfcc03f2fc337c0f2f003800f10cff300313c3f00030fc0c3f03cfc3f0f0cd
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1195t⟩
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  decide +kernel
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 719871437
noncomputable def c1196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcdc033400f1ccff3f3fcc03c4f0fcfc3f3f030000c03030fc0f033fc
noncomputable def c1196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff3fffcf0ff3c00cc0ff3f3fcc000ef003b03f2fc33403f2f0fc80033
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1196t⟩
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tl.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tr.values = true := by
  decide +kernel
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 726271437
noncomputable def c1197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc00ec03bccd0334ccd0fcbffcf3f0ffcf0f003030c3c3033f00f1
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1197t⟩
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  decide +kernel
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 729471437
noncomputable def c1198tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf0f3f3c33f3cf000c3c30fcc3ff0
noncomputable def c1198tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0dfcc40f10c34331fff0c31f0c4f31
noncomputable def c1198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1198tll c1198tlr
noncomputable def c1198trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ec3c83f2cfcbfcd3337ccd3f340f2
noncomputable def c1198trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcfcce033b0ce333b3ce
noncomputable def c1198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c1198trl c1198trr
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1198t⟩
theorem c1198tll_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tll.values = true := by
  decide +kernel
theorem c1198tlr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tlr.values = true := by
  decide +kernel
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1198tll c1198tlr (by decide +kernel) c1198tll_closed c1198tlr_closed
theorem c1198trl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198trl.values = true := by
  decide +kernel
theorem c1198trr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198trr.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c1198trl c1198trr (by decide +kernel) c1198trl_closed c1198trr_closed
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 751871437
noncomputable def c1199t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcfc03ecc0cc03f23c337f0cd300f830cd0cff000f1fc0f000303c0c3f0303c3f330cd
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1199t⟩
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 2) c1199t.values = true := by
  decide +kernel
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 758271437
noncomputable def c1200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7cfcf0f0cfc3ff03f03fc0cf000c3c30f3c3ff0
noncomputable def c1200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83f303fb0fe0ffbfcd0fc83cd3337ccd3f3703e
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1200t⟩
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tl.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200tr.values = true := by
  decide +kernel
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 1) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 761471437
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc7cf103c4cf10fc7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcf3fec3f83fe3ff83f2c0f8fcdf3343cdff340fe
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 1) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 1987079437
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13ff03fccff3ffc33f00fcc3f0c3c00c3c30f0f3cfc
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3fff3c03f3cfcfcfff20fcf3f2f3343f23fc8ff3
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 1) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 4547079437
noncomputable def c1203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd3c3f033fc003c7303c000c0f030fc0c3f03c
noncomputable def c1203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00ff03cc0ff33003c03f23c337f0cdc00c8c0f3
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1203t⟩
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tl.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203tr.values = true := by
  decide +kernel
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 2) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 8387079437
noncomputable def c1204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c3f3003fccd0334ccd0fcbffcf3f0ffcf0f003030c3c3033f00f1
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1204t⟩
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  decide +kernel
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 21187079437
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7cfcf0f0cfc3ff03f03fc0cf000c3c30f3c3ff0
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fffcd0fc83cd3337ccd3f343f3
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 707095437
noncomputable def c1206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3cffc3c3c0cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f20fcc3cd3f37fcd03c4ccdf3f0ffcfff3ccd
noncomputable def c1206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1206tl c1206tr
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1206t⟩
theorem c1206tl_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tl.values = true := by
  decide +kernel
theorem c1206tr_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206tr.values = true := by
  decide +kernel
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1206tl c1206tr (by decide +kernel) c1206tl_closed c1206tr_closed
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 707103437
noncomputable def c1207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3103c4ffc33f3cfcfff3ff0f0f3f3000c3c30f3c3f3c
noncomputable def c1207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc83f33f37fcd03cbf0d333430d3037c0d3c37ccd
noncomputable def c1207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1207tl c1207tr
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1207t⟩
theorem c1207tl_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tl.values = true := by
  decide +kernel
theorem c1207tr_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207tr.values = true := by
  decide +kernel
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1207tl c1207tr (by decide +kernel) c1207tl_closed c1207tr_closed
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 710311437
noncomputable def c1208tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff303fccc3f0f0fcfc3f0f03cfc0f0c0f0000c3f030f03c030fc
noncomputable def c1208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc4f0cd0cfc733f13cfc7f3fc003c733fcf0ff033fc3cff300f1
noncomputable def c1208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c1208tll c1208tlr
noncomputable def c1208trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3bcfcefcc380fcec3f38330eccc38c3f200fcb03f2f0fc8f30e
noncomputable def c1208trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfcff30ffcf3ff303fcf0ff3cff38ffcefff38cff3
noncomputable def c1208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c1208trl c1208trr
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1208t⟩
theorem c1208tll_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tll.values = true := by
  decide +kernel
theorem c1208tlr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tlr.values = true := by
  decide +kernel
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c1208tll c1208tlr (by decide +kernel) c1208tll_closed c1208tlr_closed
theorem c1208trl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trl.values = true := by
  decide +kernel
theorem c1208trr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trr.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c1208trl c1208trr (by decide +kernel) c1208trl_closed c1208trr_closed
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 716711437
noncomputable def c1209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337ffc03c4ccd33f3cfc00c3c30f0f0ffc
noncomputable def c1209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fc383f33fcc30ec3c83f2cfc8f0e
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1209t⟩
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tl.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209tr.values = true := by
  decide +kernel
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 1) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 719911437
noncomputable def c1210tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff0f0fcfc3f033fc0c0f3303c000c0f030fc0c3f03c
noncomputable def c1210tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcbf0cd00fcb03f20c33730cdfcff000f1c03c4f0cd
noncomputable def c1210tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1210tll c1210tlr
noncomputable def c1210trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03ccf30efcc3800f3f0c38330e00c3b030e30c3b330e
noncomputable def c1210trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3f03cc0ff3c3fcfcff3
noncomputable def c1210tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1210trl c1210trr
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1210t⟩
theorem c1210tll_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tll.values = true := by
  decide +kernel
theorem c1210tlr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tlr.values = true := by
  decide +kernel
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1210tll c1210tlr (by decide +kernel) c1210tll_closed c1210tlr_closed
theorem c1210trl_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210trl.values = true := by
  decide +kernel
theorem c1210trr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210trr.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1210trl c1210trr (by decide +kernel) c1210trl_closed c1210trr_closed
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 2) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 726311437
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf0c3cf0f3f3cffc3f30f3c3c3000c0c303cc003c
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33c383f20c3bf0eff37ccd3f340cdfff00f13334332
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 729511437
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3403103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff0e03cc30e303bc0e3c383f200c80f23f37c0d3337ccdff3400e
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 732711437
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccf0ef03830efc383f2003bfcdf334fcd00c8c0e
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 1) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 742311437
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f0ffcfcf3c3c3cf0cfcffc3cf03fc3f3000c3c3033c0c3c
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccf3e0fc833efcf8fcdff37ccd03c4ccd0f34332
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
noncomputable def c1215M : Machine 4 := unpackMachine4 745511437
noncomputable def c1215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff103c4cf1f3c7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c1215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcff3e0ff8ffe0fc833ef334fcdff34f3e
noncomputable def c1215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1215tl c1215tr
noncomputable def c1215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1215t⟩
theorem c1215tl_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tl.values = true := by
  decide +kernel
theorem c1215tr_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215tr.values = true := by
  decide +kernel
theorem c1215t_closed : every (GhostNGram.checkLocal c1215M c1215S 1) c1215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1215tl c1215tr (by decide +kernel) c1215tl_closed c1215tr_closed
noncomputable def c1215 : VerifiedNonhalting4 := ⟨c1215M,
  GhostNGram.check_neverHalts c1215M c1215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1215t_closed)⟩
noncomputable def c1216M : Machine 4 := unpackMachine4 751911437
noncomputable def c1216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c1216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcff3e0fc833e3cf8cf3
noncomputable def c1216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1216tl c1216tr
noncomputable def c1216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1216t⟩
theorem c1216tl_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tl.values = true := by
  decide +kernel
theorem c1216tr_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216tr.values = true := by
  decide +kernel
theorem c1216t_closed : every (GhostNGram.checkLocal c1216M c1216S 1) c1216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1216tl c1216tr (by decide +kernel) c1216tl_closed c1216tr_closed
noncomputable def c1216 : VerifiedNonhalting4 := ⟨c1216M,
  GhostNGram.check_neverHalts c1216M c1216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1216t_closed)⟩
noncomputable def c1217M : Machine 4 := unpackMachine4 758311437
noncomputable def c1217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f3cf0ffc3f3000c3c3003c0c3c
noncomputable def c1217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf83f30fc833e3cfbccd3f343f1fff00f13337fcd
noncomputable def c1217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1217tl c1217tr
noncomputable def c1217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1217t⟩
theorem c1217tl_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tl.values = true := by
  decide +kernel
theorem c1217tr_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217tr.values = true := by
  decide +kernel
theorem c1217t_closed : every (GhostNGram.checkLocal c1217M c1217S 1) c1217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1217tl c1217tr (by decide +kernel) c1217tl_closed c1217tr_closed
noncomputable def c1217 : VerifiedNonhalting4 := ⟨c1217M,
  GhostNGram.check_neverHalts c1217M c1217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1217t_closed)⟩
noncomputable def c1218M : Machine 4 := unpackMachine4 761511437
noncomputable def c1218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfc3cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c1218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30cf8f3efcfbfcd0ccbccd0334ccd3f343f2
noncomputable def c1218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1218tl c1218tr
noncomputable def c1218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1218t⟩
theorem c1218tl_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tl.values = true := by
  decide +kernel
theorem c1218tr_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218tr.values = true := by
  decide +kernel
theorem c1218t_closed : every (GhostNGram.checkLocal c1218M c1218S 1) c1218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1218tl c1218tr (by decide +kernel) c1218tl_closed c1218tr_closed
noncomputable def c1218 : VerifiedNonhalting4 := ⟨c1218M,
  GhostNGram.check_neverHalts c1218M c1218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1218t_closed)⟩
noncomputable def c1219M : Machine 4 := unpackMachine4 764711437
noncomputable def c1219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdfff3cfc3ff00f1fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c1219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcc3fe33fbcfe3ff8f3efcf83f2ff340f20cf80fe
noncomputable def c1219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1219tl c1219tr
noncomputable def c1219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1219t⟩
theorem c1219tl_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tl.values = true := by
  decide +kernel
theorem c1219tr_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219tr.values = true := by
  decide +kernel
theorem c1219t_closed : every (GhostNGram.checkLocal c1219M c1219S 1) c1219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1219tl c1219tr (by decide +kernel) c1219tl_closed c1219tr_closed
noncomputable def c1219 : VerifiedNonhalting4 := ⟨c1219M,
  GhostNGram.check_neverHalts c1219M c1219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1219t_closed)⟩
noncomputable def c1220M : Machine 4 := unpackMachine4 8387119437
noncomputable def c1220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfcf0cfc30f3ff000f3c3cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0fcc3f20ccc30f3f37ccd0f340cdfff00f13337fcd
noncomputable def c1220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1220tl c1220tr
noncomputable def c1220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1220t⟩
theorem c1220tl_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tl.values = true := by
  decide +kernel
theorem c1220tr_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220tr.values = true := by
  decide +kernel
theorem c1220t_closed : every (GhostNGram.checkLocal c1220M c1220S 1) c1220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1220tl c1220tr (by decide +kernel) c1220tl_closed c1220tr_closed
noncomputable def c1220 : VerifiedNonhalting4 := ⟨c1220M,
  GhostNGram.check_neverHalts c1220M c1220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1220t_closed)⟩
noncomputable def c1221M : Machine 4 := unpackMachine4 9667119437
noncomputable def c1221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c1221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3403103c4ffcfcf0cfcf3f3ffc
noncomputable def c1221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1221tll c1221tlr
noncomputable def c1221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23f37fcd03cbccdf0340cd33343cd
noncomputable def c1221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f0ccc3f3003fc0f
noncomputable def c1221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1221trl c1221trr
noncomputable def c1221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1221tl c1221tr
noncomputable def c1221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1221t⟩
theorem c1221tll_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tll.values = true := by
  decide +kernel
theorem c1221tlr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tlr.values = true := by
  decide +kernel
theorem c1221tl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1221tll c1221tlr (by decide +kernel) c1221tll_closed c1221tlr_closed
theorem c1221trl_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221trl.values = true := by
  decide +kernel
theorem c1221trr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221trr.values = true := by
  decide +kernel
theorem c1221tr_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1221trl c1221trr (by decide +kernel) c1221trl_closed c1221trr_closed
theorem c1221t_closed : every (GhostNGram.checkLocal c1221M c1221S 1) c1221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1221tl c1221tr (by decide +kernel) c1221tl_closed c1221tr_closed
noncomputable def c1221 : VerifiedNonhalting4 := ⟨c1221M,
  GhostNGram.check_neverHalts c1221M c1221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1221t_closed)⟩
noncomputable def c1222M : Machine 4 := unpackMachine4 21187119437
noncomputable def c1222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f3cf0ffc3f3000c3c3003c0c3c
noncomputable def c1222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0fc83f30cffccd3f343f1fff00f13337fcd
noncomputable def c1222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1222tl c1222tr
noncomputable def c1222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1222t⟩
theorem c1222tl_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tl.values = true := by
  decide +kernel
theorem c1222tr_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222tr.values = true := by
  decide +kernel
theorem c1222t_closed : every (GhostNGram.checkLocal c1222M c1222S 1) c1222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1222tl c1222tr (by decide +kernel) c1222tl_closed c1222tr_closed
noncomputable def c1222 : VerifiedNonhalting4 := ⟨c1222M,
  GhostNGram.check_neverHalts c1222M c1222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1222t_closed)⟩
noncomputable def c1223M : Machine 4 := unpackMachine4 22467119437
noncomputable def c1223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfcf0f3f3cf3f3cf03fc3f3000c3c3033c3ff0
noncomputable def c1223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0ccc3f30cfcfcdff37ccd0334ccd0f343f2
noncomputable def c1223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1223tl c1223tr
noncomputable def c1223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1223t⟩
theorem c1223tl_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tl.values = true := by
  decide +kernel
theorem c1223tr_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223tr.values = true := by
  decide +kernel
theorem c1223t_closed : every (GhostNGram.checkLocal c1223M c1223S 1) c1223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1223tl c1223tr (by decide +kernel) c1223tl_closed c1223tr_closed
noncomputable def c1223 : VerifiedNonhalting4 := ⟨c1223M,
  GhostNGram.check_neverHalts c1223M c1223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1223t_closed)⟩
noncomputable def c1224M : Machine 4 := unpackMachine4 726343437
noncomputable def c1224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc3ff3f3c0cf0f3c33f0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c1224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3383f3fff43f2333bcfd0ff7c3df0c40f133f4ffd
noncomputable def c1224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1224tl c1224tr
noncomputable def c1224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1224t⟩
theorem c1224tl_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tl.values = true := by
  decide +kernel
theorem c1224tr_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224tr.values = true := by
  decide +kernel
theorem c1224t_closed : every (GhostNGram.checkLocal c1224M c1224S 1) c1224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1224tl c1224tr (by decide +kernel) c1224tl_closed c1224tr_closed
noncomputable def c1224 : VerifiedNonhalting4 := ⟨c1224M,
  GhostNGram.check_neverHalts c1224M c1224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1224t_closed)⟩
noncomputable def c1225M : Machine 4 := unpackMachine4 729543437
noncomputable def c1225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3c3cfcf3cf000c3c30fcc3ff0
noncomputable def c1225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c43313ff3ffcf0c7f31
noncomputable def c1225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1225tll c1225tlr
noncomputable def c1225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3dffc7c3d0cf7f3d
noncomputable def c1225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff3bcce03c83f233383ce
noncomputable def c1225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1225trl c1225trr
noncomputable def c1225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1225tl c1225tr
noncomputable def c1225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1225t⟩
theorem c1225tll_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tll.values = true := by
  decide +kernel
theorem c1225tlr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tlr.values = true := by
  decide +kernel
theorem c1225tl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1225tll c1225tlr (by decide +kernel) c1225tll_closed c1225tlr_closed
theorem c1225trl_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225trl.values = true := by
  decide +kernel
theorem c1225trr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225trr.values = true := by
  decide +kernel
theorem c1225tr_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1225trl c1225trr (by decide +kernel) c1225trl_closed c1225trr_closed
theorem c1225t_closed : every (GhostNGram.checkLocal c1225M c1225S 1) c1225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1225tl c1225tr (by decide +kernel) c1225tl_closed c1225tr_closed
noncomputable def c1225 : VerifiedNonhalting4 := ⟨c1225M,
  GhostNGram.check_neverHalts c1225M c1225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1225t_closed)⟩
noncomputable def c1226M : Machine 4 := unpackMachine4 732743437
noncomputable def c1226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c7cf1ffc7c31f3f0ffcfff3f31
noncomputable def c1226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1226tll c1226tlr
noncomputable def c1226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0fc800e303bffd33f7cfd3ff4032
noncomputable def c1226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffce03cfcce3c3bf0e3338fce
noncomputable def c1226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1226trl c1226trr
noncomputable def c1226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1226tl c1226tr
noncomputable def c1226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1226t⟩
theorem c1226tll_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tll.values = true := by
  decide +kernel
theorem c1226tlr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tlr.values = true := by
  decide +kernel
theorem c1226tl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1226tll c1226tlr (by decide +kernel) c1226tll_closed c1226tlr_closed
theorem c1226trl_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226trl.values = true := by
  decide +kernel
theorem c1226trr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226trr.values = true := by
  decide +kernel
theorem c1226tr_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1226trl c1226trr (by decide +kernel) c1226trl_closed c1226trr_closed
theorem c1226t_closed : every (GhostNGram.checkLocal c1226M c1226S 1) c1226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1226tl c1226tr (by decide +kernel) c1226tl_closed c1226tr_closed
noncomputable def c1226 : VerifiedNonhalting4 := ⟨c1226M,
  GhostNGram.check_neverHalts c1226M c1226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1226t_closed)⟩
noncomputable def c1227M : Machine 4 := unpackMachine4 758343437
noncomputable def c1227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c1227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccfef3fbcfd03c7c3d33f43f2
noncomputable def c1227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1227tl c1227tr
noncomputable def c1227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1227t⟩
theorem c1227tl_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tl.values = true := by
  decide +kernel
theorem c1227tr_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227tr.values = true := by
  decide +kernel
theorem c1227t_closed : every (GhostNGram.checkLocal c1227M c1227S 1) c1227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1227tl c1227tr (by decide +kernel) c1227tl_closed c1227tr_closed
noncomputable def c1227 : VerifiedNonhalting4 := ⟨c1227M,
  GhostNGram.check_neverHalts c1227M c1227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1227t_closed)⟩
noncomputable def c1228M : Machine 4 := unpackMachine4 761543437
noncomputable def c1228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c4cfc00c3c30f0f3cfc
noncomputable def c1228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30fc8cfef3f8ffd33f7cfd0ff7ffd
noncomputable def c1228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1228tl c1228tr
noncomputable def c1228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1228t⟩
theorem c1228tl_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tl.values = true := by
  decide +kernel
theorem c1228tr_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228tr.values = true := by
  decide +kernel
theorem c1228t_closed : every (GhostNGram.checkLocal c1228M c1228S 1) c1228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1228tl c1228tr (by decide +kernel) c1228tl_closed c1228tr_closed
noncomputable def c1228 : VerifiedNonhalting4 := ⟨c1228M,
  GhostNGram.check_neverHalts c1228M c1228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1228t_closed)⟩
noncomputable def c1229M : Machine 4 := unpackMachine4 764743437
noncomputable def c1229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c4cfc00c3c30f0f3cfc
noncomputable def c1229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe33f7cfd0fcbcfe
noncomputable def c1229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1229tl c1229tr
noncomputable def c1229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1229t⟩
theorem c1229tl_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tl.values = true := by
  decide +kernel
theorem c1229tr_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229tr.values = true := by
  decide +kernel
theorem c1229t_closed : every (GhostNGram.checkLocal c1229M c1229S 1) c1229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1229tl c1229tr (by decide +kernel) c1229tl_closed c1229tr_closed
noncomputable def c1229 : VerifiedNonhalting4 := ⟨c1229M,
  GhostNGram.check_neverHalts c1229M c1229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1229t_closed)⟩
noncomputable def c1230M : Machine 4 := unpackMachine4 710351437
noncomputable def c1230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f0f1f03f0f0fc0cff3303cfc0f0f030000c3c030fc0c0c0fc
noncomputable def c1230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf380ff30cf3b33ce3cf3803f23c038f0fd0c3f730fdfc3f7f00e
noncomputable def c1230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1230tl c1230tr
noncomputable def c1230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1230t⟩
theorem c1230tl_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tl.values = true := by
  decide +kernel
theorem c1230tr_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230tr.values = true := by
  decide +kernel
theorem c1230t_closed : every (GhostNGram.checkLocal c1230M c1230S 2) c1230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1230tl c1230tr (by decide +kernel) c1230tl_closed c1230tr_closed
noncomputable def c1230 : VerifiedNonhalting4 := ⟨c1230M,
  GhostNGram.check_neverHalts c1230M c1230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1230t_closed)⟩
noncomputable def c1231M : Machine 4 := unpackMachine4 719951437
noncomputable def c1231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f433fc003c7f03c000c33030fc0c0f0fc
noncomputable def c1231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccc033f00cf300e3c3f7f0fd00fcbf00e
noncomputable def c1231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1231tl c1231tr
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1231t⟩
theorem c1231tl_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tl.values = true := by
  decide +kernel
theorem c1231tr_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231tr.values = true := by
  decide +kernel
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 2) c1231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1231tl c1231tr (by decide +kernel) c1231tl_closed c1231tr_closed
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 732751437
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f3f0ffcfff3c3c00c3c3030f0cfc
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc0e03cc00ef3f40320fc8c0e
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 751951437
noncomputable def c1233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc3f30fc8cfdf3f7c3efff3cfc3ff3c3c00c3c3033f00f1
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1233t⟩
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  decide +kernel
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 764751437
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfe0fcbc3e33f83fe
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 4547159437
noncomputable def c1235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcf30fcc3f2f3f703233cc0f13ff3ffc33f0030f0c3c3cf3f0cfd
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1235t⟩
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  decide +kernel
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 707175437
noncomputable def c1236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f20fcccfdfff00f1f3f7cfc0ff3c3c00c3c3033f0ffc
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1236t⟩
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  decide +kernel
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 707183437
noncomputable def c1237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfffd0fc83fd33f7cfd3ff40f13ff3ffc33f0030f0c3c3cf3f03f1
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1237t⟩
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  decide +kernel
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 710391437
noncomputable def c1238tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f000fcc03f0c0fc0c0f3303c000c0f030fc0c3f03c
noncomputable def c1238tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f700f10c3f730fd3cff3f3fcfc3f033fcccff000f1
noncomputable def c1238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c1238tll c1238tlr
noncomputable def c1238trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf38c3cef0f3833cef0fc803ce00fcb03f230fcb03ce
noncomputable def c1238trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff30ffcf3ff33ffcccff3fcf380ff3c3fcfcff3
noncomputable def c1238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1238trl c1238trr
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1238t⟩
theorem c1238tll_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tll.values = true := by
  decide +kernel
theorem c1238tlr_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tlr.values = true := by
  decide +kernel
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c1238tll c1238tlr (by decide +kernel) c1238tll_closed c1238tlr_closed
theorem c1238trl_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238trl.values = true := by
  decide +kernel
theorem c1238trr_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238trr.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1238trl c1238trr (by decide +kernel) c1238trl_closed c1238trr_closed
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 2) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 716791437
noncomputable def c1239tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fcfcff3f0fc0cff333fc0c0f3f03c000c0f030fc0c0f0fc
noncomputable def c1239tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20003803f2c0fc8c3f23c3f7f0fdc03c430fdcc3f40032
noncomputable def c1239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1239tll c1239tlr
noncomputable def c1239trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce3cf38c3cef0f3833cef033803ce0033b00ce3033b03ce
noncomputable def c1239trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff3003cf00f303fcfcff3
noncomputable def c1239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c1239trl c1239trr
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1239t⟩
theorem c1239tll_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tll.values = true := by
  decide +kernel
theorem c1239tlr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tlr.values = true := by
  decide +kernel
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1239tll c1239tlr (by decide +kernel) c1239tll_closed c1239tlr_closed
theorem c1239trl_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239trl.values = true := by
  decide +kernel
theorem c1239trr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239trr.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c1239trl c1239trr (by decide +kernel) c1239trl_closed c1239trr_closed
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 726391437
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcc3cefff43f23f3bcfd0ff40f13ff3ffc33f4ffd
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 729591437
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c433dfff3cfc3ff0331fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f30f38ccef338fce0fcbffd03cbcfdfcf4cfd3ff40ce
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 732791437
noncomputable def c1242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40f133f4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3ff380f30f38f0efc38fcef03800e3038332fff40320fc830e
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1242t⟩
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 742391437
noncomputable def c1243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffe0fc8cfdf3f43fefff3cfc3ff3c3c00c3c3033f00f1
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1243t⟩
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  decide +kernel
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 745591437
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff83f2f3f4ffdfff43fe
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 758391437
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff83f20fc4cfdf3f43fe
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 761591437
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefffbffdf3f43fd3ff43f2
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 764791437
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffe0fc8cfdf3f43fefff3cfc3ff3c3c00c3c3033f00f1
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 8387199437
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3f3fff43f20f3fcfd0ff40f13ff3ffc33f4ffd
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 9667199437
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf433103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c3f3033fccf0fcbffd03cbcfdfcf4cfd3ff40f3
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 21187199437
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f20fc4cfdf3f43f3
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 22467199437
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3fffffdf3f43fd3ff43f2
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 710255457
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c4f0cd0c0c73031003c433fcccff3003c000c0003cf00f3f3fc
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff3c3fcfcff30033b00ce00fcb03f2f0fcbc0ce
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 713455457
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33400f1c03c7000dccff3f3fc000c3c03c0cff33031
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3c3fcfcff33ffcfc0ce00fcb03f2f0fc80ff3
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 2) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 716655457
noncomputable def c1254tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33031ccff0f3fcfcff3303c000c3c03c0c0f033fc
noncomputable def c1254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f2c00c803f2c0fcbf0cd003c700f13c3340032
noncomputable def c1254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1254tll c1254tlr
noncomputable def c1254trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3cc33800f3c03cfc0cec0038c00e3033830ce
noncomputable def c1254trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c1254trl c1254trr
noncomputable def c1254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1254tl c1254tr
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1254t⟩
theorem c1254tll_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tll.values = true := by
  decide +kernel
theorem c1254tlr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tlr.values = true := by
  decide +kernel
theorem c1254tl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1254tll c1254tlr (by decide +kernel) c1254tll_closed c1254tlr_closed
theorem c1254trl_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254trl.values = true := by
  decide +kernel
theorem c1254trr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254trr.values = true := by
  decide +kernel
theorem c1254tr_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c1254trl c1254trr (by decide +kernel) c1254trl_closed c1254trr_closed
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 2) c1254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1254tl c1254tr (by decide +kernel) c1254tl_closed c1254tr_closed
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 726255457
noncomputable def c1255tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9616ee5cc4d605bb973009a80ae9c0026b7bba70009600ae5cc0012e996a7000496ee9b000000000601358000058c00120196a70004deee9b0
noncomputable def c1255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5dd3c254b160016ee40005dd3281026a000e05409addd381500017bba782b05800028102597bb97313585eee5cc00317bb97300000003281
noncomputable def c1255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3245270476) c1255tll c1255tlr
noncomputable def c1255trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4ddd365500000194e0ab05def7bb906177bdeee400495d3655ac165bdeee418596f7bb9ac1602deee418580b7bb94b165bdeee52c5def7bb9
noncomputable def c1255trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1329d20d3585ef772e00317bddcb80000ca74834d605bddcb800c16f772e4d600015cb809600b772e02585bddcb80965ef772e
noncomputable def c1255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61232002) c1255trl c1255trr
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1289967336377) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbdee5bdc05bddd3bddc5bb80573a6500ca00140018000), (unpackWindows 6 3 5 0xc01354d6004b00048000), c1255t⟩
theorem c1255tll_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tll.values = true := by
  decide +kernel
theorem c1255tlr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tlr.values = true := by
  decide +kernel
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3245270476) c1255tll c1255tlr (by decide +kernel) c1255tll_closed c1255tlr_closed
theorem c1255trl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255trl.values = true := by
  decide +kernel
theorem c1255trr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255trr.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61232002) c1255trl c1255trr (by decide +kernel) c1255trl_closed c1255trr_closed
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1289967336377) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 729455457
noncomputable def c1256tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c5646ac1cb74591ab072dc0016ac1cb70071ab072dc5646ac0004806599c00125ac6671cb7000058c00000000601cb700001804cdc0001630004c6b199c
noncomputable def c1256tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x133745915d472dc5ac5751cb715915d44cdc5645751cb745915d44cdc0015751cb700715d472dc5ac6ac1cb746b1ab072dc001575133700715d4
noncomputable def c1256tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3025738416) c1256tlll c1256tllr
noncomputable def c1256tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16e580038b99b96000e2e66e580007150266000dc54000322cb259b960000a04000000328172dd1ac575133746b15d45b960000a056e58000715
noncomputable def c1256tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26e5d62c8b9026758b22e66e5b22c8b90266c8b22e56e5d62c8b99b9638b22e40998e2c8b99b9602b22e409980ac8b95b9638b22e56e5b22c8b9
noncomputable def c1256tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1573435132089) c1256tlrl c1256tlrr
noncomputable def c1256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320457803220) c1256tll c1256tlr
noncomputable def c1256trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b9602b1d156e58e2c7455b96000dd166e580037455b9602b1d166e5b2358b95b9758d62e66e58e358b99b9602d62e56e58e358b95b96c8d62e66e5d6358b9
noncomputable def c1256trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x998e357455b96c8d5d1409980b57455b9638d5d166e58e357459b9758b1d156e580b57455b96c8b1d166e5b22c7455b9758b1d166e580b5745
noncomputable def c1256trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2672960915269) c1256trll c1256trlr
noncomputable def c1256trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cb7007162e4cdc01c58b800046b138272dc00158b9337000562e026758d5d1400032358d90266c8d5d156e5d6357459b9758d5d140000065382
noncomputable def c1256trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xca74830001589d20d33746b162e00125645938004c59164e72dc5ac58b933716b162e4cdc56458b9cb7459162e4cdd16458b9cb746b162e
noncomputable def c1256trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973291652654) c1256trrl c1256trrr
noncomputable def c1256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2672998700869) c1256trl c1256trr
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1573435168953) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x5635646a38d405ac6b12d631644ac88071ac58c8b071600ac00ca00140018000), (unpackWindows 7 3 5 0x4cd337396e9b96b72c0048000), c1256t⟩
theorem c1256tlll_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlll.values = true := by
  decide +kernel
theorem c1256tllr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tllr.values = true := by
  decide +kernel
theorem c1256tll_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3025738416) c1256tlll c1256tllr (by decide +kernel) c1256tlll_closed c1256tllr_closed
theorem c1256tlrl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlrl.values = true := by
  decide +kernel
theorem c1256tlrr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlrr.values = true := by
  decide +kernel
theorem c1256tlr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1573435132089) c1256tlrl c1256tlrr (by decide +kernel) c1256tlrl_closed c1256tlrr_closed
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320457803220) c1256tll c1256tlr (by decide +kernel) c1256tll_closed c1256tlr_closed
theorem c1256trll_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trll.values = true := by
  decide +kernel
theorem c1256trlr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trlr.values = true := by
  decide +kernel
theorem c1256trl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2672960915269) c1256trll c1256trlr (by decide +kernel) c1256trll_closed c1256trlr_closed
theorem c1256trrl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trrl.values = true := by
  decide +kernel
theorem c1256trrr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trrr.values = true := by
  decide +kernel
theorem c1256trr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973291652654) c1256trrl c1256trrr (by decide +kernel) c1256trrl_closed c1256trrr_closed
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2672998700869) c1256trl c1256trr (by decide +kernel) c1256trl_closed c1256trr_closed
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1573435168953) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 735855457
noncomputable def c1257tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fcf03f3f3f0300f3c03cfc3c033f0000c0c0303c3c0f3f0
noncomputable def c1257tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33730f1cc03430cdcc0c400f130ff3c3fc0cff030f1
noncomputable def c1257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1257tll c1257tlr
noncomputable def c1257trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0338ffcd00fc8c0ce03f343fcd0cf3733cd3cf373fcd
noncomputable def c1257trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3f33cfcccff33cccccf33330f3bc3ce0cccc0f33
noncomputable def c1257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1257trl c1257trr
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1257t⟩
theorem c1257tll_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tll.values = true := by
  decide +kernel
theorem c1257tlr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tlr.values = true := by
  decide +kernel
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1257tll c1257tlr (by decide +kernel) c1257tll_closed c1257tlr_closed
theorem c1257trl_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257trl.values = true := by
  decide +kernel
theorem c1257trr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257trr.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1257trl c1257trr (by decide +kernel) c1257trl_closed c1257trr_closed
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 742255457
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0310cff330313c0c4f03c000c3c03ccc0f3f03c
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fccf0fefc3f830fe3c33403f2f03fb30fe
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 745455457
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03400f10c3c730f1f00f033fc000c0c030300f33031
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff300ff8c3fef0ff8c0fecc334f0cd00fcbc0fe
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 758255457
noncomputable def c1260tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fcf0ff3c03c00ff303fc3cfc3f3f0000c033f0ccfc0c03c
noncomputable def c1260tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33430cdcc334f0cdcc0c400f1ccff0f3fcfcff300f1
noncomputable def c1260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c1260tll c1260tlr
noncomputable def c1260trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcbffcd00fcb03f20ff373fcdc3f34cfcdf3f34ffcd
noncomputable def c1260trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff3303fbc0fe03fcfcff3
noncomputable def c1260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1260trl c1260trr
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1260t⟩
theorem c1260tll_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tll.values = true := by
  decide +kernel
theorem c1260tlr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tlr.values = true := by
  decide +kernel
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c1260tll c1260tlr (by decide +kernel) c1260tll_closed c1260tlr_closed
theorem c1260trl_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trl.values = true := by
  decide +kernel
theorem c1260trr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260trr.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1260trl c1260trr (by decide +kernel) c1260trl_closed c1260trr_closed
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 761455457
noncomputable def c1261tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d570005ab4001256c6670004c5b199c4cdc0016ad1d57000058c00000000601d5700001804cdc0001630004806599c
noncomputable def c1261tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d5745b1ab4b55c56c6ad000b15b1ab44cdd16c6ad133715b1ab44cdc01c6ad1d570071ab4b55c01c6ad1d5715b1ab4
noncomputable def c1261tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3115730361012) c1261tlll c1261tllr
noncomputable def c1261tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26ea80038b9abaa0001c5409980037150000d8b6c940000003281002d16c6ad26e58000281ab960000a066ea8000715
noncomputable def c1261tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5aa38b62e66ea8e2d8b9abaa38b62e416a80ad8b9026602b62e66ea80ad8b9abaa02b62e40998e2d8b9
noncomputable def c1261tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2949166151865) c1261tlrl c1261tlrr
noncomputable def c1261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3115803417268) c1261tll c1261tlr
noncomputable def c1261trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16a80ad745026602b5d166ea80ad745abaa02b5d166ea80037459baad8b62e6aeab62d8b905aad8b62e6aea8003745
noncomputable def c1261trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x65382abaad8b5d1416ab62d7450000d8b6364099b62d7459baa38b5d16aea8e2d74505aa38b5d166eab62d745
noncomputable def c1261trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41219708741) c1261trll c1261trlr
noncomputable def c1261trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x133715b16d64cdc01c5b59d5700716d6b55c01c5b5800495b16ce4cdc0015ab9d5700056aeb55c0015ab8004c5b16ce
noncomputable def c1261trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd89d20c00b45b16d60000329d20dd5745b16d6b55c56c5b5800b15b16d64cdd16c5b5ad5745b16d6
noncomputable def c1261trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016241456854) c1261trrl c1261trrr
noncomputable def c1261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73077634) c1261trl c1261trr
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41261652153) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22d895b100e2d8b471680ad00ca00140018000), (unpackWindows 10 3 5 0xb02d5abab3754099daae755c99b80048000), c1261t⟩
theorem c1261tlll_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlll.values = true := by
  decide +kernel
theorem c1261tllr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tllr.values = true := by
  decide +kernel
theorem c1261tll_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3115730361012) c1261tlll c1261tllr (by decide +kernel) c1261tlll_closed c1261tllr_closed
theorem c1261tlrl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlrl.values = true := by
  decide +kernel
theorem c1261tlrr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlrr.values = true := by
  decide +kernel
theorem c1261tlr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2949166151865) c1261tlrl c1261tlrr (by decide +kernel) c1261tlrl_closed c1261tlrr_closed
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3115803417268) c1261tll c1261tlr (by decide +kernel) c1261tll_closed c1261tlr_closed
theorem c1261trll_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trll.values = true := by
  decide +kernel
theorem c1261trlr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trlr.values = true := by
  decide +kernel
theorem c1261trl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41219708741) c1261trll c1261trlr (by decide +kernel) c1261trll_closed c1261trlr_closed
theorem c1261trrl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trrl.values = true := by
  decide +kernel
theorem c1261trrr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trrr.values = true := by
  decide +kernel
theorem c1261trr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016241456854) c1261trrl c1261trrr (by decide +kernel) c1261trrl_closed c1261trrr_closed
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73077634) c1261trl c1261trr (by decide +kernel) c1261trl_closed c1261trr_closed
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41261652153) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 1987063457
noncomputable def c1262tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73fc3ff3ffc33f3cfc00c00fcc3f03fc
noncomputable def c1262tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0340cdc33700d03c70f10034c0d
noncomputable def c1262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1262tll c1262tlr
noncomputable def c1262trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf2f3c83f2ff340f20f373cd3f370f2
noncomputable def c1262trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cff3ffc83f3cfcfff3
noncomputable def c1262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1262trl c1262trr
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1262t⟩
theorem c1262tll_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tll.values = true := by
  decide +kernel
theorem c1262tlr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tlr.values = true := by
  decide +kernel
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1262tll c1262tlr (by decide +kernel) c1262tll_closed c1262tlr_closed
theorem c1262trl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262trl.values = true := by
  decide +kernel
theorem c1262trr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262trr.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1262trl c1262trr (by decide +kernel) c1262trl_closed c1262trr_closed
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 3267063457
noncomputable def c1263tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4ffc00c0cfcf3f3ffc
noncomputable def c1263tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ccd0f340cd003700df0370cd
noncomputable def c1263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1263tll c1263tlr
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fff3cfccff30f3fff2cfc8ff2f3c80f2c3c8cf20fc83f3
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1263t⟩
theorem c1263tll_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tll.values = true := by
  decide +kernel
theorem c1263tlr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tlr.values = true := by
  decide +kernel
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1263tll c1263tlr (by decide +kernel) c1263tll_closed c1263tlr_closed
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 5827063457
noncomputable def c1264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fff0031c0c7cfc00c0c3033f0ffc
noncomputable def c1264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cdcf340cd003700df0370cd
noncomputable def c1264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1264tll c1264tlr
noncomputable def c1264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33fcbff200cc3f2c3c8cf2f3cb3f2
noncomputable def c1264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf3fcfff3003f0cf
noncomputable def c1264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c1264trl c1264trr
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1264t⟩
theorem c1264tll_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tll.values = true := by
  decide +kernel
theorem c1264tlr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tlr.values = true := by
  decide +kernel
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1264tll c1264tlr (by decide +kernel) c1264tll_closed c1264tlr_closed
theorem c1264trl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264trl.values = true := by
  decide +kernel
theorem c1264trr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264trr.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c1264trl c1264trr (by decide +kernel) c1264trl_closed c1264trr_closed
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
