import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c1057M : Machine 4 := unpackMachine4 483433297
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c1c0304c0c10f0070c013300400c10c00700f00c0303030000c30030003c00c01
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30300c0f0303c03fb003e003f8c00330c080302c0c0b00cd30f0400cd30008003e
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 483433457
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c1c0307c0c13f0070c01f300400c13c00700f00c0f03030000c30030003c00c01
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c0fc303c03fb003e003f80303f0c080302c0c0b00cdf0f0400cdf0008003e
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xf0fcc00), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 2) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 483593217
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c0302000f800c1000c030300300400cd
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 483753217
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30300c0800c2000f800c1000c030300300400cd
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 2) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 1763913217
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c000f00308003e00c0c00c1003340c01000c0303000c040302
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 2) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 3043913217
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00c0c00c3000f80302003080003003340301003040001000c03030030040002
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 2) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 4323913217
noncomputable def c1063t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00c0c00c3000f80302003080003003340301003040001000c03030030040002
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1063t⟩
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 2) c1063t.values = true := by
  decide +kernel
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 8163913217
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf340020c040c10334cf03fc033000c0c303cc0001
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf0f0c00f0c3c0030c0c03e03083c20cf80c3
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 14563913217
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c003f00308003e00c0c00c1003340c01000c0303000c040302
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 15843913217
noncomputable def c1066tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30043001030070001000c0303000004c001
noncomputable def c1066tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033700c100334c3010f0040301c0c0400c1
noncomputable def c1066tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52225) c1066tll c1066tlr
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00c3c030f0303c000c030330c0c003e0030b00c2c0c0b000230008030230c080003
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1066t⟩
theorem c1066tll_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tll.values = true := by
  decide +kernel
theorem c1066tlr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tlr.values = true := by
  decide +kernel
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52225) c1066tll c1066tlr (by decide +kernel) c1066tll_closed c1066tlr_closed
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 17123913217
noncomputable def c1067tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc010c0040c01c30070001000c0303000004c001
noncomputable def c1067tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x800cdc033400c100c07030130c0700c1
noncomputable def c1067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c1067tll c1067tlr
noncomputable def c1067trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf800c2c030b030230008300200c08c302
noncomputable def c1067trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00c3c030f0303c000cc00300c0cc303
noncomputable def c1067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c1067trl c1067trr
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1067t⟩
theorem c1067tll_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tll.values = true := by
  decide +kernel
theorem c1067tlr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tlr.values = true := by
  decide +kernel
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c1067tll c1067tlr (by decide +kernel) c1067tll_closed c1067tlr_closed
theorem c1067trl_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trl.values = true := by
  decide +kernel
theorem c1067trr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067trr.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c1067trl c1067trr (by decide +kernel) c1067trl_closed c1067trr_closed
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 2) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 22243913217
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c003f00308003e00c0c00c1003340c01000c0303000c040302
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 484233217
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83030c083cd000803e0304ff00004f3000c0c3033c00cd
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 485033217
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83030cc83cd00c803e0304ff00004f3000c0c3033c00cd
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 485193217
noncomputable def c1071tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12286214c4002000371d2454000dc75515000371d0000000c80400021882010000000060004380001808a8e00006000000dc8201
noncomputable def c1071tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x545437219155152188645000837219149150dc86458aa2000d4e40022188645012237214c62a88dc85310122000d4e49152188645
noncomputable def c1071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381728744753) c1071tll c1071tlr
noncomputable def c1071trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x245401ba288915390c8a25454e432288002006e8a22454c432289515310c8a224540000e39515000038e0008c432288002390c8a2
noncomputable def c1071trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22a8806e42b0122e4310ae2a8b90c42b012201b90ac048b10c42b0000c43104c000390c413000001b904e2a8b10c42b
noncomputable def c1071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448746608802) c1071trl c1071trr
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536871822) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1b9c86310c1b9086200018000), (unpackWindows 6 3 5 0x22a88091545448a80020000), c1071t⟩
theorem c1071tll_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tll.values = true := by
  decide +kernel
theorem c1071tlr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tlr.values = true := by
  decide +kernel
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381728744753) c1071tll c1071tlr (by decide +kernel) c1071tll_closed c1071tlr_closed
theorem c1071trl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trl.values = true := by
  decide +kernel
theorem c1071trr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trr.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448746608802) c1071trl c1071trr (by decide +kernel) c1071trl_closed c1071trr_closed
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536871822) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 3045353217
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcdc033700c1cf00400c1303070c0133007f030000c03030030043c01
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3f03033c0f8030330c0f30f2000f8c33200ccb03320c3cb003e
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 2) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 4325353217
noncomputable def c1073tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c01c3004cc010f007f030000c030303c0c00c01
noncomputable def c1073tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cc8f0cd00cc830cdc030400cdc033730cd
noncomputable def c1073tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1073tll c1073tlr
noncomputable def c1073trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f8003e0c0f830f2003cb00f2303cb30f2
noncomputable def c1073trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3cc30f0cc3c030f00c0f030330c0f030f
noncomputable def c1073tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1073trl c1073trr
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c1073t⟩
theorem c1073tll_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tll.values = true := by
  decide +kernel
theorem c1073tlr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tlr.values = true := by
  decide +kernel
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1073tll c1073tlr (by decide +kernel) c1073tll_closed c1073tlr_closed
theorem c1073trl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trl.values = true := by
  decide +kernel
theorem c1073trr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073trr.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1073trl c1073trr (by decide +kernel) c1073trl_closed c1073trr_closed
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 5605353217
noncomputable def c1074tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x301c0c04cc010f0073c01fc0c00c01000c030303c0c30c01
noncomputable def c1074tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc830cdcc334f0cdc030400cd0cc0733010030700cd
noncomputable def c1074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49921) c1074tll c1074tlr
noncomputable def c1074trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f8003e0c0fb303e303c830f230cc800f2c03cb30f2
noncomputable def c1074trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3f030f30c3c330fc030cc0c3c0c0cc3030030c030f
noncomputable def c1074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c1074trl c1074trr
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c1074t⟩
theorem c1074tll_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tll.values = true := by
  decide +kernel
theorem c1074tlr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tlr.values = true := by
  decide +kernel
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49921) c1074tll c1074tlr (by decide +kernel) c1074tll_closed c1074tlr_closed
theorem c1074trl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074trl.values = true := by
  decide +kernel
theorem c1074trr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074trr.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c1074trl c1074trr (by decide +kernel) c1074trl_closed c1074trr_closed
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 9445353217
noncomputable def c1075tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8e6399340020e0e64d0008000e074935800381d5d56000e07400000032010000e6208066b38000180000000006000438000180aace00006000000e08201
noncomputable def c1075tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x49b98e5b29aeae6396c800231cc9a20009073268800200709a200080000e38935800038e5d56e6399549358e0e6555d563839955755800038e
noncomputable def c1075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 632896939605) c1075tll c1075tlr
noncomputable def c1075trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9aea000d70aaba80035c224d601c2ae97558070aba0126000d709755b1ccaba24d70732aeaaba8e0e5b2012638396ca6ba8e0e5b224d6c732ae9755c1ccaba
noncomputable def c1075trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26ba807072faaea01c1cbe6bac1cc72faaeb0731cbc049807072f9aeac731cbeabab1cc72f0001073104c00000704130126c731cbc049c1cc72f
noncomputable def c1075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52216851) c1075trl c1075trr
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936341587378) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c0707398e8398c7300018000), (unpackWindows 7 3 5 0x155d66ba80935d5649ac0020000), c1075t⟩
theorem c1075tll_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tll.values = true := by
  decide +kernel
theorem c1075tlr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tlr.values = true := by
  decide +kernel
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 632896939605) c1075tll c1075tlr (by decide +kernel) c1075tll_closed c1075tlr_closed
theorem c1075trl_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trl.values = true := by
  decide +kernel
theorem c1075trr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075trr.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52216851) c1075trl c1075trr (by decide +kernel) c1075trl_closed c1075trr_closed
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 2) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936341587378) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 10725353217
noncomputable def c1076tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ad38d6b5c8011eb5caf02ad380035c8ab4e01ad7200478072bc0000000006000438000180ab4e00006000478d72bc0
noncomputable def c1076tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x255ab5ae474956806b91d255a35ae474002000391d0000000c8040000e4820100017920804956800391d
noncomputable def c1076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2943039747528) c1076tll c1076tlr
noncomputable def c1076trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20e507d6012a000db2804a8e576ca012ab95db280020072aa20008b95e4f4002000038e255a0000e380024af2aa2
noncomputable def c1076trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12ab5ca0dc04a8072837012a35ca0dc0000072413255a01c8f789568d723de255ab5c8f780004af2413
noncomputable def c1076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 585435094) c1076trl c1076trr
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 551909693) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb95c72bcaf25ae435c80392d6b1ad601ac0018000), (unpackWindows 4 3 5 0x12a4ab40020000), c1076t⟩
theorem c1076tll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tll.values = true := by
  decide +kernel
theorem c1076tlr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlr.values = true := by
  decide +kernel
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2943039747528) c1076tll c1076tlr (by decide +kernel) c1076tll_closed c1076tlr_closed
theorem c1076trl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trl.values = true := by
  decide +kernel
theorem c1076trr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trr.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 585435094) c1076trl c1076trr (by decide +kernel) c1076trl_closed c1076trr_closed
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 551909693) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 12005353217
noncomputable def c1077tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x915800038e9cd60000e3a735800371d0008000dc74915800371d00080000e3800000032010000c6208062b380001800000000060004380001809ace00006000000dc8201
noncomputable def c1077tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12237326c89198dcc9b22466e6326ca339b98c9b29ce6e6326ca339b18c9b29ce6c6326c8048b18c9b20008e632288002006e8a22466c6326c8048b98c9b2
noncomputable def c1077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 588826786) c1077tll c1077tlr
noncomputable def c1077trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2339806e62f9ce601b98bc000006e4130000c63104c000398c413012201b98bc04880035ba8ce6000d6ea339806e9b29ce637326c8919806e9b29ce601ba6ca73980035ba
noncomputable def c1077trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ce6373193e7398dcc64f8ce6e63193e739b98c64f2466373193e739b18c64f0122e63193c919b18c64f0008373191c048b18c64f8ce6c63193c919b98c64f
noncomputable def c1077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 588826183) c1077trl c1077trr
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2420631194034) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x370dcc7318c6300018000), (unpackWindows 8 3 5 0x9ce719cc91980919cd648ac0020000), c1077t⟩
theorem c1077tll_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tll.values = true := by
  decide +kernel
theorem c1077tlr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tlr.values = true := by
  decide +kernel
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 588826786) c1077tll c1077tlr (by decide +kernel) c1077tll_closed c1077tlr_closed
theorem c1077trl_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077trl.values = true := by
  decide +kernel
theorem c1077trr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077trr.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 588826183) c1077trl c1077trr (by decide +kernel) c1077trl_closed c1077trr_closed
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 2) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2420631194034) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 15845353217
noncomputable def c1078tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8000e0740000e0820100008a208066d380001800000000060004380001807a8e00006000000003201
noncomputable def c1078tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x23d438228f5b36800381d000838228f4936800381d53d4000e075af5000381d9bd4000e075536800381d
noncomputable def c1078tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 615522514973) c1078tllll c1078tlllr
noncomputable def c1078tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6cda8a228f4936a288a3d54da8a228f5af52288a3d23d48a228f54f52288a3d9bd48a228f66d98e08a3d012638228f5ea98e08a3d54da38228f5af50e08a3d9bd438228f49368e08a3d6cda38228f40022288a3d
noncomputable def c1078tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1440170936893) c1078tlll c1078tllr
noncomputable def c1078tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x54de8a215466d7a28855124de8a21544047a28855154de3821545b378e085517a9e8a215466d78e08551011e3821545ea78e0855154de000d505ea9a288a3d9b668a228f493780035416cde000d5049378e08551
noncomputable def c1078tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x53d5045268800241149a223d5045268953680709a29bd401c268893680709a26cda01c26894f500709a2000801c26888f500709a254da0000e38002000038e9bd40000e38936800038e6cda0000e39af500709a2
noncomputable def c1078tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870360249681) c1078tlrl c1078tlrr
noncomputable def c1078tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19766217277) c1078tll c1078tlr
noncomputable def c1078trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1263821b49ea980036c29b66000db09b36d1149a224db4452689536d1149a20126000db09af551149a223d544526894f551149a26cdb045268a6f541149a224db0452689536c1149a20009445268a6f551149a2
noncomputable def c1078trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9b5f04510ac047c11442b7a9f04510ad537807042b9b5e01c10ac937807042b6cde01c10ac047807042b0001045104c00051144139b668a21b4a6d98e086d201268a21b49ea9a2886d2000001c104dea7807042b
noncomputable def c1078trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107098826450) c1078trll c1078trlr
noncomputable def c1078trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7aa74451ede6d9c1147b701274451edc049c1147b77aa601c1ede6d980707b77aa70451eddb37d11442b24df44510ad537d11442b7a9f44510ad537c11442b6cdf04510ac047d11442b9b5f44510ac04980707b7
noncomputable def c1078trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6cdb4451f3c936d1147cf54db4451f3daf551147cf23d54451f3d4f551147cf9bd54451f3db36c1147cf24db0451f3d536c1147cf6bd50451f3c00241147cf23d50451f3d4f541147cf9bd50451f3c00251147cf
noncomputable def c1078trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669809846199) c1078trrl c1078trrr
noncomputable def c1078tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 633441698859) c1078trl c1078trr
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852541323682) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1445208a0070451038200018000), (unpackWindows 18 3 5 0x26d9bd530126d9bd537926f9b5ef53c047b66d54da49b66f535ea53d447a80020000), c1078t⟩
theorem c1078tllll_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tllll.values = true := by
  decide +kernel
theorem c1078tlllr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tlllr.values = true := by
  decide +kernel
theorem c1078tlll_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 615522514973) c1078tllll c1078tlllr (by decide +kernel) c1078tllll_closed c1078tlllr_closed
theorem c1078tllr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tllr.values = true := by
  decide +kernel
theorem c1078tll_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1440170936893) c1078tlll c1078tllr (by decide +kernel) c1078tlll_closed c1078tllr_closed
theorem c1078tlrl_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tlrl.values = true := by
  decide +kernel
theorem c1078tlrr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tlrr.values = true := by
  decide +kernel
theorem c1078tlr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870360249681) c1078tlrl c1078tlrr (by decide +kernel) c1078tlrl_closed c1078tlrr_closed
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19766217277) c1078tll c1078tlr (by decide +kernel) c1078tll_closed c1078tlr_closed
theorem c1078trll_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078trll.values = true := by
  decide +kernel
theorem c1078trlr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078trlr.values = true := by
  decide +kernel
theorem c1078trl_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107098826450) c1078trll c1078trlr (by decide +kernel) c1078trll_closed c1078trlr_closed
theorem c1078trrl_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078trrl.values = true := by
  decide +kernel
theorem c1078trrr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078trrr.values = true := by
  decide +kernel
theorem c1078trr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669809846199) c1078trrl c1078trrr (by decide +kernel) c1078trrl_closed c1078trrr_closed
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 633441698859) c1078trl c1078trr (by decide +kernel) c1078trl_closed c1078trr_closed
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852541323682) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 17125353217
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33200334f0cdfc3340c01000c03030fc0c000c1
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33f00c0c333f3ccfcf03e3c3cbf0f2000fbf03e
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 2) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 18405353217
noncomputable def c1080tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5ce6000e07400032882010008000e074935800381d9cce000060000000032010000000060004380001809ace00006000000e08201
noncomputable def c1080tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c6328f66b98d8ca3d5ce636328f67398d8ca3d9ce601b28f40020d8ca3d012601b28f66b9806ca3d5ce601b28f49358d8ca3d
noncomputable def c1080tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695494645789) c1080tlll c1080tllr
noncomputable def c1080tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c652689739800038e9ce60000e3800200709a29ce6c6328f4002000038e0126c6328f66b9b18ca3d5ce6c6328f4935800038e
noncomputable def c1080tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17398d8c9b29ce601b26c89358d8c9b29ae636326ca6b9806c9b25ce6000e6ca73980039b224d601b26c9739806c9b2
noncomputable def c1080tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661134907826) c1080tlrl c1080tlrr
noncomputable def c1080tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 632888543805) c1080tll c1080tlr
noncomputable def c1080trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12601c1ebc049b18c5d2000001c104c00031944139ce6c6326c804980035c224d6c6326ca6b9b18c9b25ce6c6326c80498d8c5d2
noncomputable def c1080trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26b98d947cf9ce601c1f3c0020d947cf24d63651f3e6b980707cf24de000d90d73780036439cde000d90d73980707cf
noncomputable def c1080trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19781994415) c1080trll c1080trlr
noncomputable def c1080trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9cde01b194c047806c6539ade01b194d737806c6539ae6c651f3d739b1947cf9ce63651f3c00231947cf24d6c651f3e739b1947cf
noncomputable def c1080trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2737b18c6539adec63194c937b18c6535cdec63194e7378d8c6539ade363194c9378d8c6535cde363194c047b18c653
noncomputable def c1080trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19207341651) c1080trrl c1080trrr
noncomputable def c1080tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1595997243343) c1080trl c1080trr
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2695508838834) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xc650038318c1b1801b00018000), (unpackWindows 7 3 5 0x139cd739cd73012649ac0020000), c1080t⟩
theorem c1080tlll_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tlll.values = true := by
  decide +kernel
theorem c1080tllr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tllr.values = true := by
  decide +kernel
theorem c1080tll_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695494645789) c1080tlll c1080tllr (by decide +kernel) c1080tlll_closed c1080tllr_closed
theorem c1080tlrl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tlrl.values = true := by
  decide +kernel
theorem c1080tlrr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tlrr.values = true := by
  decide +kernel
theorem c1080tlr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661134907826) c1080tlrl c1080tlrr (by decide +kernel) c1080tlrl_closed c1080tlrr_closed
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 632888543805) c1080tll c1080tlr (by decide +kernel) c1080tll_closed c1080tlr_closed
theorem c1080trll_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trll.values = true := by
  decide +kernel
theorem c1080trlr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trlr.values = true := by
  decide +kernel
theorem c1080trl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19781994415) c1080trll c1080trlr (by decide +kernel) c1080trll_closed c1080trlr_closed
theorem c1080trrl_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trrl.values = true := by
  decide +kernel
theorem c1080trrr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trrr.values = true := by
  decide +kernel
theorem c1080trr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19207341651) c1080trrl c1080trrr (by decide +kernel) c1080trrl_closed c1080trrr_closed
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1595997243343) c1080trl c1080trr (by decide +kernel) c1080trl_closed c1080trr_closed
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 2) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2695508838834) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 22245353217
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x255a35ae5740022e51755255a01ae574956800391d00003920804002000391d00083945d540000003201ab6e35ad722adbad6b5c8ab6e000d7200000000180010e0000602ad38000180ab6e01ad72000045c8201
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4aad728b7012a01ca2dc04a8d728b7000128b904c956ad72bc6012a000db280000072413255a01caf1804a8e516ba012ab945ae80024a2eaa200080000e38956800038e000801caa889568d72bc6
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 641742584157) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb5c86b900725ca239465172d6b1ad601ac0018000), (unpackWindows 4 3 5 0x12a4ab40020000), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 641742584157) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 485513217
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340c1003430d33c0ff000c0c303cc0001
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0c3033c0ccc30cf800300c833200f8c03
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 485833237
noncomputable def c1083tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccfc0cf00fc0ff003c33303cc0c3000c30300cc30f0
noncomputable def c1083tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc010304001cf30fccc0070cc3330f0c0c3330c03303cc
noncomputable def c1083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c1083tll c1083tlr
noncomputable def c1083trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33200c83cdcf37032033400dc0373c133043c13f070cd
noncomputable def c1083trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0cc03000f0030c0f0fe0ffb33ec0f833e03fb3fe
noncomputable def c1083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1083trl c1083trr
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1083t⟩
theorem c1083tll_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tll.values = true := by
  decide +kernel
theorem c1083tlr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tlr.values = true := by
  decide +kernel
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c1083tll c1083tlr (by decide +kernel) c1083tll_closed c1083tlr_closed
theorem c1083trl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083trl.values = true := by
  decide +kernel
theorem c1083trr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083trr.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1083trl c1083trr (by decide +kernel) c1083trl_closed c1083trr_closed
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 485833257
noncomputable def c1084tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c303f0cfc0ff003c30f000c0c303cc0cf0
noncomputable def c1084tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100370c10f073c130073013f30001c0040c1
noncomputable def c1084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c1084tll c1084tlr
noncomputable def c1084trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fcb0320ccb3320f373cdcc340cdc334032
noncomputable def c1084trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c3030ffb3fe0cf80fec3f8003
noncomputable def c1084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1084trl c1084trr
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1084t⟩
theorem c1084tll_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tll.values = true := by
  decide +kernel
theorem c1084tlr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tlr.values = true := by
  decide +kernel
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c1084tll c1084tlr (by decide +kernel) c1084tll_closed c1084tlr_closed
theorem c1084trl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084trl.values = true := by
  decide +kernel
theorem c1084trr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084trr.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1084trl c1084trr (by decide +kernel) c1084trl_closed c1084trr_closed
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 485833277
noncomputable def c1085tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f30ff03030f0c03c30f000c0c303cc0cf0
noncomputable def c1085tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334fc1003700dc3043c1c004c0103073c1
noncomputable def c1085tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1085tll c1085tlr
noncomputable def c1085trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e0cfb0f2cfc803ec0c83320f373cd00cb332
noncomputable def c1085trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303cff800303fb0fe0ffb003
noncomputable def c1085tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1085trl c1085trr
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1085t⟩
theorem c1085tll_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tll.values = true := by
  decide +kernel
theorem c1085tlr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tlr.values = true := by
  decide +kernel
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1085tll c1085tlr (by decide +kernel) c1085tll_closed c1085tlr_closed
theorem c1085trl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085trl.values = true := by
  decide +kernel
theorem c1085trr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085trr.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1085trl c1085trr (by decide +kernel) c1085trl_closed c1085trr_closed
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 485833297
noncomputable def c1086tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc303ff00c0300cf0000c030300c3c033f0
noncomputable def c1086tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3403c1003343f010c0040c010cc0400c1
noncomputable def c1086tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c1086tll c1086tlr
noncomputable def c1086trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf8c3f233fc8c0f2300c8033203cc8ccf2
noncomputable def c1086trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f0cccc330f0c0f03033f8c00300c0cc0c3
noncomputable def c1086tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1086trl c1086trr
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1086t⟩
theorem c1086tll_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tll.values = true := by
  decide +kernel
theorem c1086tlr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tlr.values = true := by
  decide +kernel
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c1086tll c1086tlr (by decide +kernel) c1086tll_closed c1086tlr_closed
theorem c1086trl_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086trl.values = true := by
  decide +kernel
theorem c1086trr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086trr.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1086trl c1086trr (by decide +kernel) c1086trl_closed c1086trr_closed
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 2) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 485993217
noncomputable def c1087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf83030cc83cd00c803e0304ff00004f3000c0c3033c00cd
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1087t⟩
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  decide +kernel
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 547433217
noncomputable def c1088t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e0c0c00203343cd00f8cf03fc033000c0c303cc00c1
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1088t⟩
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  decide +kernel
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 547593217
noncomputable def c1089t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300c0c00c2000080c02000f800c1000340001000c0303000c0400cd
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1089t⟩
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 2) c1089t.values = true := by
  decide +kernel
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 547753217
noncomputable def c1090t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30300c0800c2000f800cd000c03030003040c02
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1090t⟩
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 2) c1090t.values = true := by
  decide +kernel
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 548233217
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf83030f3400200f8ff00304f3000c0c3033c00cd
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 1829193217
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc30cb00cd030cb300d30307c0c10033400c13cc07f3010cc040030c00c03030ccc0700c1
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00ff0c0cc00fc0c0f003e00c0cc303f03cbfc32303cb3c32f30c83c323f0c8003e
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 3109193217
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300cb00cd000cb300d0030700c100334f3010cc0733010c00400300c0c30001cc007f301
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf003fc3033003f0303000f8030330c0cc0f23f0cbfc320f0cb0c32330cbcc32cf0cbc0f2
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 4389193217
noncomputable def c1094tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cb0032300c800cdc0307300dc0337f301ccc04f301cc00400300c0c030010cc0400c1
noncomputable def c1094tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00ff0c0cc00fc0c0c003e00c0cc303303c8fc32ff0c83c32330cbcc32cf0cbc0f2
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199730) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1094t⟩
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tl.values = true := by
  decide +kernel
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tr.values = true := by
  decide +kernel
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199730) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 5669193217
noncomputable def c1095t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc00f000f80c32303cb00030033400c1cc0373001000c030300cc04c032
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1095t⟩
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 2) c1095t.values = true := by
  decide +kernel
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 8229193217
noncomputable def c1096t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033003c0c32303c8003e00307300d000c030300cc0400cd
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1096t⟩
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 2) c1096t.values = true := by
  decide +kernel
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 9509193217
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc00f303c8c032030c8003ecc0343301003043001000c03030cc00400cd
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 2) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 10789193217
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c800c1cc03400cd3c007f001000c03030cc0043301
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003c003e00c0cc00ffc0c80c320c0cb30323c0c8c0f2
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 2) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 12069193217
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0cc00f303c8003e0c00f300d003343301000c03030003040c32
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 14629193217
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd3033400c1cc037330d0ccc33330000c03030cc0c03301
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330fc03030cc0cc03f333c8003e333340c32303c80c3e
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 15909193217
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303300fcc0f2300c80c32000f800c1cc0373001000c030300cc0400cd
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 17189193217
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c1cc034f001000c03030cc0043301
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc0303300fcc0f2f00cb3032030c8003e
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 18469193217
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd3333400cdcc037330d3033733300cc073030000c030300ccc000c1
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fccc3f00c0c3303ccc0c0c3e330f8003e303c8ccf2300fb3003
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 2) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 21029193217
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcdccc373f0dcc0343f01003073c0d0f3c03f300c3c03c30000c030300ccc03301
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330fcc33f03c0c0c3e00c0cc03f30fc8c0f2333c803cd033373ccd030c8003e
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 2) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 22309193217
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc3400cdcc03400c10c3073c0dcccc33c300ccc33030000c030300f0c03301
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f330fc0303030f8cc3e0cc0cccf2000f80c3203334cccd303c8c03e
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 24869193217
noncomputable def c1106tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3373f0d003373c0d00307300dccc3433010c3c03cf00ccc000300c0c03c300fcc03f01
noncomputable def c1106tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cfcc03f330fc30c300c0c0f030f30c0c3e30fc8003e303cb3ccd00f340c32333c8033e
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1106t⟩
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  decide +kernel
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 3109353217
noncomputable def c1107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd30307c0c10033400c1000c03030fc0c300c1
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c83c32cf0c8cc32fc3340c32c30cbcc32
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1107tll c1107tlr
noncomputable def c1107trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00fbf0f2000fbf3320cccb33323ccc8f0f2
noncomputable def c1107trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3f330f3cc3fc30300c0f030330c0c330f
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1107t⟩
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  decide +kernel
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  decide +kernel
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 4389353217
noncomputable def c1108tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd3c33400cdc033430cdfc0c000c1000c030303c0c300c1
noncomputable def c1108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333323ccc8fc32ff0c83332f30c83c32030cb0c32330cb3c32
noncomputable def c1108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1108tll c1108tlr
noncomputable def c1108trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e00c0c003e0c0fb303ef03c8f0f2003cb00f2303cbf0f2
noncomputable def c1108trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3c330fccc3cf30fc0c3cc30f30c0fc30300c3fc30f
noncomputable def c1108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197379) c1108trl c1108trr
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1108t⟩
theorem c1108tll_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tll.values = true := by
  decide +kernel
theorem c1108tlr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tlr.values = true := by
  decide +kernel
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1108tll c1108tlr (by decide +kernel) c1108tll_closed c1108tlr_closed
theorem c1108trl_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108trl.values = true := by
  decide +kernel
theorem c1108trr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108trr.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197379) c1108trl c1108trr (by decide +kernel) c1108trl_closed c1108trr_closed
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 2) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 5669353217
noncomputable def c1109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccbf0cd030c833320030400cd000c03030fc0c0f0cd
noncomputable def c1109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3fc0c30cc3cf30ffc0f803033c3cbf0f2000f8c0c3
noncomputable def c1109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1109tl c1109tr
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1109t⟩
theorem c1109tl_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tl.values = true := by
  decide +kernel
theorem c1109tr_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109tr.values = true := by
  decide +kernel
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1109tl c1109tr (by decide +kernel) c1109tl_closed c1109tr_closed
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 9509353217
noncomputable def c1110tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6ddb0741d74f56c1d075d25db0741d740038e507556dda000e494003c1d075500090741d74f568003925000107408040020003925bb520000600000000018001120000602ad480001800000000c8049768003925
noncomputable def c1110tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1ea3941aeaadbc1d06babb6f0741ae807ac1d06ba000f283aaa80038072aaa012f0741ae9b76800048e00080001238f56800048e00010728e08f568e5075d25da3941d75b768e5075d00003928e08003ba0eaaa
noncomputable def c1110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 551880541) c1110tll c1110tlr
noncomputable def c1110trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbb6e000db2807a80036caab6e000db289768072bc26ddb283af08f568072bc26dda01caf08f56ca0ebc26ddae83af080024a0ebc23d5ae83af0aadb8e506babb6e3941ae80023a0ebc225dae83af08976ca0ebc2
noncomputable def c1110trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbb6e01ca0dc04b8072837ab6e01ca0deedbca0e837012f283a0deadbca0e83701ea01ca0deedbba0e837012ee83a0deadbba0e8370001283a07c0004a0e513000001c944c0003a0e81f01eae83a0dc07aca0e837
noncomputable def c1110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60876051) c1110trl c1110trr
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20281886394) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1c872841d0941ce8380018000), (unpackWindows 10 3 5 0x2edbd5b7012e03d5b7692ed3d5a001c0020000), c1110t⟩
theorem c1110tll_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tll.values = true := by
  decide +kernel
theorem c1110tlr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tlr.values = true := by
  decide +kernel
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 551880541) c1110tll c1110tlr (by decide +kernel) c1110tll_closed c1110tlr_closed
theorem c1110trl_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110trl.values = true := by
  decide +kernel
theorem c1110trr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110trr.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60876051) c1110trl c1110trr (by decide +kernel) c1110trl_closed c1110trr_closed
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 2) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20281886394) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
