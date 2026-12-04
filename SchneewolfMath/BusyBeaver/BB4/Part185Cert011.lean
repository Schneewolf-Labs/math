import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c1234M : Machine 4 := unpackMachine4 11584319437
noncomputable def c1234tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c03f0ffc3f3000c3c300cc00f0
noncomputable def c1234tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc3cf3f3c03f3cfc
noncomputable def c1234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1234tll c1234tlr
noncomputable def c1234trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c3c2000cffd0fc4cfdf3f7ffd
noncomputable def c1234trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf0f303fc0f0c3ff0f
noncomputable def c1234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1234trl c1234trr
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1234t⟩
theorem c1234tll_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tll.values = true := by
  decide +kernel
theorem c1234tlr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tlr.values = true := by
  decide +kernel
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1234tll c1234tlr (by decide +kernel) c1234tll_closed c1234tlr_closed
theorem c1234trl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234trl.values = true := by
  decide +kernel
theorem c1234trr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234trr.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1234trl c1234trr (by decide +kernel) c1234trl_closed c1234trr_closed
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 11712319437
noncomputable def c1235t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0c3f403c203c0c00fc000c0f0300c0f000f1
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1235t⟩
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 2) c1235t.values = true := by
  decide +kernel
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 11904319437
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff3cfc03f0cfc0ff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3c3fc0f0c3ff0f003c0030c0fffdf3f4ffd0f08c0f
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 11968319437
noncomputable def c1237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc43fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c1237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1237tll c1237tlr
noncomputable def c1237trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffd03083c2f3f43fd03c40fd33f4ffd
noncomputable def c1237trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0f0f3cfcff03c30f0f0c00f303cf0f
noncomputable def c1237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c1237trl c1237trr
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1237t⟩
theorem c1237tll_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tll.values = true := by
  decide +kernel
theorem c1237tlr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tlr.values = true := by
  decide +kernel
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1237tll c1237tlr (by decide +kernel) c1237tll_closed c1237tlr_closed
theorem c1237trl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237trl.values = true := by
  decide +kernel
theorem c1237trr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237trr.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c1237trl c1237trr (by decide +kernel) c1237trl_closed c1237trr_closed
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 12032319437
noncomputable def c1238tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c1238tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfcfcf00fc33f03fc
noncomputable def c1238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1238tll c1238tlr
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cf0ff03c30ffc3c00f000c303000bcfd3ff7ffd0f08c0f
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1238t⟩
theorem c1238tll_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tll.values = true := by
  decide +kernel
theorem c1238tlr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tlr.values = true := by
  decide +kernel
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1238tll c1238tlr (by decide +kernel) c1238tll_closed c1238tlr_closed
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 12352319437
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fd00f0bc0fc003c430fdcc0f000fc000c0f0300c0f0c0fc
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3fff3300f3cc3cf0fccf3f333cf0bf3c203cccff33
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 12544319437
noncomputable def c1240tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c1240tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfcfcf00fc33f03fc
noncomputable def c1240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1240tll c1240tlr
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cf0ff03c30ffc3c00f00cc333fff4cfdf3f4ffd0f08c0f
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1240t⟩
theorem c1240tll_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tll.values = true := by
  decide +kernel
theorem c1240tlr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tlr.values = true := by
  decide +kernel
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1240tll c1240tlr (by decide +kernel) c1240tll_closed c1240tlr_closed
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 12608319437
noncomputable def c1241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff3cfc03f0cfc0ff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3c3fc0f0c3ff0f003c0330ccfffdf3f4ffd0f08c0f
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1241t⟩
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tl.values = true := by
  decide +kernel
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241tr.values = true := by
  decide +kernel
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 1) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 12672319437
noncomputable def c1242tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c1242tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c1242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c1242tll c1242tlr
noncomputable def c1242trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0c20f080330ff4ffd03f4cfdf3f7ffd
noncomputable def c1242trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3c3cf3f3c30f003cc0ff03cf0f
noncomputable def c1242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1242trl c1242trr
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1242t⟩
theorem c1242tll_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tll.values = true := by
  decide +kernel
theorem c1242tlr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tlr.values = true := by
  decide +kernel
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c1242tll c1242tlr (by decide +kernel) c1242tll_closed c1242tlr_closed
theorem c1242trl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242trl.values = true := by
  decide +kernel
theorem c1242trr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242trr.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1242trl c1242trr (by decide +kernel) c1242trl_closed c1242trr_closed
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 14080319437
noncomputable def c1243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0f08cfdf3f43fff3f00fc33f0c3c00c3c30f0f00f1
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1243t⟩
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  decide +kernel
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 15360319437
noncomputable def c1244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffccfd0f080fc00c3c3030f00f1
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1244t⟩
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  decide +kernel
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 16649919437
noncomputable def c1245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcffccce0ffcfc20f0b3c2c038cfd03c70f103f0030f0c0c3cc3f0002
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1245t⟩
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  decide +kernel
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 16665919437
noncomputable def c1246tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f3f3000c3c300cc3cf0
noncomputable def c1246tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc03c43fc03f0cfcf3f0ffc
noncomputable def c1246tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1246tll c1246tlr
noncomputable def c1246trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef0383c23ff7ffd000800e
noncomputable def c1246trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcfcefc38ccef33bfce
noncomputable def c1246tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1246trl c1246trr
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1246t⟩
theorem c1246tll_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tll.values = true := by
  decide +kernel
theorem c1246tlr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tlr.values = true := by
  decide +kernel
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1246tll c1246tlr (by decide +kernel) c1246tll_closed c1246tlr_closed
theorem c1246trl_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246trl.values = true := by
  decide +kernel
theorem c1246trr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246trr.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1246trl c1246trr (by decide +kernel) c1246trl_closed c1246trr_closed
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 16675519437
noncomputable def c1247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3f83c233f83ff33f40fc03c4c3c00c3c30f0f3cfd
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1247t⟩
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  decide +kernel
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 16678719437
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f40fc00c3c3030f3c31
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 16681919437
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f4cf1f3c4cfd30f00fc00c3030f0c00f1
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fe0f0bc3e33f8ffe
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 16691519437
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3ffc3c203c4cfdf3f4cfe
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 16697919437
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcffff3f83fef3f43c233f8ffe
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
noncomputable def c1252M : Machine 4 := unpackMachine4 16701119437
noncomputable def c1252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f43c233f80fc00c3c3030f00f1
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1252t⟩
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  decide +kernel
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 18112319437
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020f0b0f133f7cfd03f30fc00c3c3030f00f1
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccff3f0bfc2f00fcff
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 18304319437
noncomputable def c1254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff00fc3ff3ffcfd03c4cfdf0f0030f0c0c3c03f03c2
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1254t⟩
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  decide +kernel
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 18368319437
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40fc00c3c3030f00f1
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff00cc3ff0fccff
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 18944319437
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33f3cfc03c7c3c00c3c3030f00fc
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0bc33f0ffcff
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 19008319437
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff3f40f133f4c3c00c3c3003f03c2
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 20480319437
noncomputable def c1258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc03f0cfcf3f0c3c00c3c300fc3c3c
noncomputable def c1258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0f083ff3ffccfdfff00f10fc7cfd
noncomputable def c1258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1258tl c1258tr
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1258t⟩
theorem c1258tl_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tl.values = true := by
  decide +kernel
theorem c1258tr_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258tr.values = true := by
  decide +kernel
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1258tl c1258tr (by decide +kernel) c1258tl_closed c1258tr_closed
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 21760319437
noncomputable def c1259tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33ea35b62b0003000379433ea000e2b2b1a80038ac019e0001231f58800048c00000000600cf48000180ac520000602358800048c
noncomputable def c1259tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30d6d7cc019eb6aead1f58adabab48d62b6aead1f58806bab433ead5b62b2b1ab56d8ac019e01aead2358806bab4
noncomputable def c1259tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962065119404) c1259tll c1259tlr
noncomputable def c1259trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19ed5b57540678d6d5d57d6235b57563588d6d5d5019e000d695f5880035a50000000ca040000d6d9990000d5b666635880035a5
noncomputable def c1259trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b1aadab6c733ea01adb1eb1a806b6c733eab6adb1c003006b6bf8d62d5b575400000653020000b6ccc080032dab6bf
noncomputable def c1259tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2154116339157) c1259trl c1259trr
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 861329356) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1ab68d6d5b5601ac0018000), (unpackWindows 7 3 5 0x158d4cfac6b17d62033c0030000), c1259t⟩
theorem c1259tll_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tll.values = true := by
  decide +kernel
theorem c1259tlr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tlr.values = true := by
  decide +kernel
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962065119404) c1259tll c1259tlr (by decide +kernel) c1259tll_closed c1259tlr_closed
theorem c1259trl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259trl.values = true := by
  decide +kernel
theorem c1259trr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259trr.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2154116339157) c1259trl c1259trr (by decide +kernel) c1259trl_closed c1259trr_closed
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 861329356) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 23043519437
noncomputable def c1260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f13ff03fccff3ffc33f00fcc3f0c3c00c3c30f0f3cfc
noncomputable def c1260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3f3bfcecffffc20f3b3c2f3f43c23f0b3ce
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1260t⟩
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  decide +kernel
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 23049919437
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70f133f7ffccff0ffc03c7cfcc3f0cfcf0f0030f0c0c3c03f03fc
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffff3b3ce3f383ffc33800e0338fc20f0b3c2ff083ce
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 23053119437
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03c70f13ff03fccff3ffc33f00fcc3f0c3c00c3c30f0f3cfc
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffc0ffc3ff3ff3f383cecf38fc20f0b3c2ff0bfce
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 23059519437
noncomputable def c1263tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaa7a000ead018e8003ab4000d175e6513dab62e5a4c76ad8b96913da800048cc76a0001233b54800018000000000600d34800018001a600012300030003994
noncomputable def c1263tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd8baf813da8db14eced531db7b1000c476dec401a6d8b9373b55edb1db8ed5201b7b13b558db1db8063ad8eead0d348db1db834d3b6c76e000c006dec4
noncomputable def c1263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2928821910196) c1263tll c1263tlr
noncomputable def c1263trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x194c080003ae530201a6d8eda953dab63b6adc76ad8edab406980036a54f6a000da9400000032814f6bb6c53b31daedb14ec0001175ca071da80036a5
noncomputable def c1263trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a9ec76d8d7063b1db635c003476d8cfaa7a01b635c18e806d8d7ed53b6c5dd800c6db17760001b6c706bb548db1776003036c5dd8003006d8cf
noncomputable def c1263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14359578) c1263trl c1263trr
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3425921864940) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x363b8bafb6c46d8b62e8eda01b40018000), (unpackWindows 9 3 5 0x31daa7a00631daa7b501a7daa40030000), c1263t⟩
theorem c1263tll_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263tll.values = true := by
  decide +kernel
theorem c1263tlr_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263tlr.values = true := by
  decide +kernel
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2928821910196) c1263tll c1263tlr (by decide +kernel) c1263tll_closed c1263tlr_closed
theorem c1263trl_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263trl.values = true := by
  decide +kernel
theorem c1263trr_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263trr.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14359578) c1263trl c1263trr (by decide +kernel) c1263trl_closed c1263trr_closed
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3425921864940) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 23065919437
noncomputable def c1264tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c03f0ffc3f3000c3c300cc00f0
noncomputable def c1264tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc3cf3f3c03f3cfc
noncomputable def c1264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1264tll c1264tlr
noncomputable def c1264trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0c083c2003bffd33f7cfd3ff4002
noncomputable def c1264trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fffff383ff3ffc3ce0c38f0efc38fce
noncomputable def c1264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1264trl c1264trr
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1264t⟩
theorem c1264tll_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tll.values = true := by
  decide +kernel
theorem c1264tlr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tlr.values = true := by
  decide +kernel
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1264tll c1264tlr (by decide +kernel) c1264tll_closed c1264tlr_closed
theorem c1264trl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264trl.values = true := by
  decide +kernel
theorem c1264trr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264trr.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1264trl c1264trr (by decide +kernel) c1264trl_closed c1264trr_closed
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 23075519437
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe33f7cfd0f08ffe
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 23078719437
noncomputable def c1266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff0f083fef3f4ffdfff4ffe
noncomputable def c1266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1266tl c1266tr
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1266t⟩
theorem c1266tl_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tl.values = true := by
  decide +kernel
theorem c1266tr_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266tr.values = true := by
  decide +kernel
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1266tl c1266tr (by decide +kernel) c1266tl_closed c1266tr_closed
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 23081919437
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf133c4ffcf3f03fcfff3c3c03f3c3000c303030f0cfc
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffffe0ff8ffe0fffc3e33fbc0233f7cfd0f0bcfe
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 23085119437
noncomputable def c1268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffef3f43c20ff8cff
noncomputable def c1268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1268tl c1268tr
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1268t⟩
theorem c1268tl_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tl.values = true := by
  decide +kernel
theorem c1268tr_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268tr.values = true := by
  decide +kernel
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1268tl c1268tr (by decide +kernel) c1268tl_closed c1268tr_closed
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 23091519437
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff0f083fe0fc4cfdf3f4ffe
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 23094719437
noncomputable def c1270tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x239daded9ac9e76b7b66b279d80039ac05b6000e6b239d80039ac05b6b7b66b2db9800048ccee60001233734800018000000000600d14800018001a200012300030003894
noncomputable def c1270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdcf2f6af6f00032ded8d4dcf201af6f000b3dabdbc3472f6af6f33b9b56fcb4002c01af6f0068b56fcb4b6e635bf2d33b98d6fcb4b6e6d5bf2d0d1c806bdbc
noncomputable def c1270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28065594548) c1270tll c1270tlr
noncomputable def c1270trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd5bec6800b0d6f6ee00000194c080003db5302000035bec68068aded5e5b6e6b7b57973b980035a501a2000d696db980035a50000b7b6b673b9aded5e5
noncomputable def c1270trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8e76f6adf3e79dbdab7cf8e7601adf3e79d806b7cf05b6f6adf3c003006b7c7000cf6adf1cd1cb56f6eedcf235bdbb800b356f6eedcf2d5bdbb816d806b7cf
noncomputable def c1270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 901017695982) c1270trl c1270trr
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd5bc6b7aded7b5601ac0018000), (unpackWindows 11 3 5 0x13cee39d82dbdcf268e400b6773b6e603440030000), c1270t⟩
theorem c1270tll_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tll.values = true := by
  decide +kernel
theorem c1270tlr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tlr.values = true := by
  decide +kernel
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28065594548) c1270tll c1270tlr (by decide +kernel) c1270tll_closed c1270tlr_closed
theorem c1270trl_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trl.values = true := by
  decide +kernel
theorem c1270trr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270trr.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 901017695982) c1270trl c1270trr (by decide +kernel) c1270trl_closed c1270trr_closed
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 2) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 23097919437
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe33f7cfd0f08ffe
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 24704319437
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfcf3f3f3cf0f0f3c03f3cf0ffc033000c3c30fcc0c3c
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff0f083c30fffcfd3ff40f13ff3ffc33f7ffd
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 24768319437
noncomputable def c1273tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c1273tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3f3c03f033c00f0c3cf0f0f3c
noncomputable def c1273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1273tll c1273tlr
noncomputable def c1273trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f43310ff0ffcfff00f1
noncomputable def c1273trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3c23ff7ffd03083c3
noncomputable def c1273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1273trl c1273trr
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1273t⟩
theorem c1273tll_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tll.values = true := by
  decide +kernel
theorem c1273tlr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tlr.values = true := by
  decide +kernel
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1273tll c1273tlr (by decide +kernel) c1273tll_closed c1273tlr_closed
theorem c1273trl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273trl.values = true := by
  decide +kernel
theorem c1273trr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273trr.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1273trl c1273trr (by decide +kernel) c1273trl_closed c1273trr_closed
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 24832319437
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc0fc0c3c00c3c3003c3c3c
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3c30ffcffff3f430203c43f133f43c2
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 25344319437
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3fffcfd03c43f133f43c2
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 25408319437
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3fffcfd03c43f133f43c2
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 25472319437
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3c203c4cfdf3f43f3
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 92975457
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf103c70f1cff30fc0ff0c31c0f03f0cfc00f000c3030c3c00fc
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f3030f380cec33b3cecf08fcd0f08c0dcfc4ff13334fc2
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 156975457
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc70f130c40f133c70fc0ff303c00c303003f33fc
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf030f3b3ce0c0cfc203383c23334fcdcf0b0ce
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 220975457
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf130340f1cff0c31c3c40fcc3f003c00c3030c0f03fc
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0f3cec3383ce0c0f3c23f0b0c23f340c20f080ce
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 412975457
noncomputable def c1281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccfc003cc0f333000c303030c30f0
noncomputable def c1281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4f3103c73fc03f30fc0ff0c31
noncomputable def c1281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1281tll c1281tlr
noncomputable def c1281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08ccd3f340cd3fc4c0d3c370cd
noncomputable def c1281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c3ce3f080cec33b3ce
noncomputable def c1281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1281trl c1281trr
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1281t⟩
theorem c1281tll_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tll.values = true := by
  decide +kernel
theorem c1281tlr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tlr.values = true := by
  decide +kernel
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1281tll c1281tlr (by decide +kernel) c1281tll_closed c1281tlr_closed
theorem c1281trl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281trl.values = true := by
  decide +kernel
theorem c1281trr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281trr.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1281trl c1281trr (by decide +kernel) c1281trl_closed c1281trr_closed
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 476975457
noncomputable def c1282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033cccc30f000c30300cc33f0
noncomputable def c1282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c4f3103c4031c3f03fccff3031
noncomputable def c1282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1282tll c1282tlr
noncomputable def c1282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308fcd030b0c23034f0d3fc400dc034ccd
noncomputable def c1282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cf38303cc0f0cecf08fc203383ce
noncomputable def c1282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1282trl c1282trr
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1282t⟩
theorem c1282tll_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tll.values = true := by
  decide +kernel
theorem c1282tlr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tlr.values = true := by
  decide +kernel
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1282tll c1282tlr (by decide +kernel) c1282tll_closed c1282tlr_closed
theorem c1282trl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282trl.values = true := by
  decide +kernel
theorem c1282trr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282trr.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1282trl c1282trr (by decide +kernel) c1282trl_closed c1282trr_closed
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 540975457
noncomputable def c1283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f303cccf00fcccc30f000c30300cc33f0
noncomputable def c1283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d33c4ff130340f1cff0c313cc70f1
noncomputable def c1283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1283tll c1283tlr
noncomputable def c1283trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ecf08fc20038c023f34002c0083c2
noncomputable def c1283trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c003c3383cecf3b003
noncomputable def c1283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1283trl c1283trr
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1283t⟩
theorem c1283tll_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tll.values = true := by
  decide +kernel
theorem c1283tlr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tlr.values = true := by
  decide +kernel
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1283tll c1283tlr (by decide +kernel) c1283tll_closed c1283tlr_closed
theorem c1283trl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283trl.values = true := by
  decide +kernel
theorem c1283trr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283trr.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1283trl c1283trr (by decide +kernel) c1283trl_closed c1283trr_closed
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 604975457
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c400fc033f000f133cc0c3f0000c0c030330c0cff0
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c0fce0000c0c030fc3403c20ffc4300d0f03403ce
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 2) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 732975457
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf103c70f1cff30fc0ff0c31c0f0ff0ffc0cf000c3030f3c00fc
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccccf33cf3b0ce0f383333f083c2cf0b3cd33343cd3f340ce
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 796975457
noncomputable def c1286t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f380f330c03403c200f3830f10cfc400fc000c0c030003c43ff1
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1286t⟩
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 2) c1286t.values = true := by
  decide +kernel
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 860975457
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d00f0830f1cc3c4300d303f3c0fc000c0c030003f000f1
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc3f33cfcccff3330f3bc3ce3cf0bf3c200f380f33
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 2) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 1052975457
noncomputable def c1288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c33c33f0c0f00f000c3030ccc30f0
noncomputable def c1288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4c31c3f03fccff0f31
noncomputable def c1288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1288tll c1288tlr
noncomputable def c1288trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20f373cd3f34f0dcfc4ff13034ccd
noncomputable def c1288trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccc3ce3f080cec33b3ce
noncomputable def c1288tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1288trl c1288trr
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1288t⟩
theorem c1288tll_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tll.values = true := by
  decide +kernel
theorem c1288tlr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tlr.values = true := by
  decide +kernel
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1288tll c1288tlr (by decide +kernel) c1288tll_closed c1288tlr_closed
theorem c1288trl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288trl.values = true := by
  decide +kernel
theorem c1288trr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288trr.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1288trl c1288trr (by decide +kernel) c1288trl_closed c1288trr_closed
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 1116975457
noncomputable def c1289tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf003cc0f30f000c3030ccc33f0
noncomputable def c1289tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4f3103c73fc03f30fc0ff0c31
noncomputable def c1289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1289tll c1289tlr
noncomputable def c1289trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08ccd3f340cd3fc4c0d3c370cd
noncomputable def c1289trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccc3ce3f080cec33b3ce
noncomputable def c1289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1289trl c1289trr
noncomputable def c1289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1289tl c1289tr
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1289t⟩
theorem c1289tll_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tll.values = true := by
  decide +kernel
theorem c1289tlr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tlr.values = true := by
  decide +kernel
theorem c1289tl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1289tll c1289tlr (by decide +kernel) c1289tll_closed c1289tlr_closed
theorem c1289trl_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289trl.values = true := by
  decide +kernel
theorem c1289trr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289trr.values = true := by
  decide +kernel
theorem c1289tr_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1289trl c1289trr (by decide +kernel) c1289trl_closed c1289trr_closed
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1289tl c1289tr (by decide +kernel) c1289tl_closed c1289tr_closed
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 1180975457
noncomputable def c1290tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30f000c3030ccc33f0
noncomputable def c1290tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4c31c3f03fccff0f31
noncomputable def c1290tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1290tll c1290tlr
noncomputable def c1290trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0b0c23308fcd3034f0d33340c2
noncomputable def c1290trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333cccc3ce3f080cec33b3ce
noncomputable def c1290tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1290trl c1290trr
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1290t⟩
theorem c1290tll_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tll.values = true := by
  decide +kernel
theorem c1290tlr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tlr.values = true := by
  decide +kernel
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1290tll c1290tlr (by decide +kernel) c1290tll_closed c1290tlr_closed
theorem c1290trl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290trl.values = true := by
  decide +kernel
theorem c1290trr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290trr.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1290trl c1290trr (by decide +kernel) c1290trl_closed c1290trr_closed
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 1244975457
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1033f000f10c3c4cff0000c0c03030fc000fc
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc0cf300fcc0fce0fc3403c200f380f33
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 2) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 124975457
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c4c0d30c40f1c3c70fc0ff303c00c303003f33fc
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c3fecff83c33f080fe3f343c2cf0b0fe
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 188975457
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30340cdc3c4c3103c4cf10ff00fcc3f003c00c3030c0f33fc
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3cffb0fe0ff83c33f083c2cf0b3cd33343cd3f340fe
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 252975457
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c4c0d30c40f1c3c70fc0ff303c00c303003f33fc
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c3fecff83c33f080fe3f343c2cf0b0fe
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 444975457
noncomputable def c1295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cc3c33f000f333000c30300cc0f30
noncomputable def c1295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c313cc43fcccf00fcc3f33fc
noncomputable def c1295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1295tll c1295tlr
noncomputable def c1295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c334ccd3f34f0d33c4ff130340cd
noncomputable def c1295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c3fe3f080fec3fb3fe
noncomputable def c1295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1295trl c1295trr
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1295t⟩
theorem c1295tll_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tll.values = true := by
  decide +kernel
theorem c1295tlr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tlr.values = true := by
  decide +kernel
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1295tll c1295tlr (by decide +kernel) c1295tll_closed c1295tlr_closed
theorem c1295trl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295trl.values = true := by
  decide +kernel
theorem c1295trr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295trr.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1295trl c1295trr (by decide +kernel) c1295trl_closed c1295trr_closed
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 508975457
noncomputable def c1296tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf33f000f303c03c30f000c3030ccc03f0
noncomputable def c1296tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f3103c70f130c4331c3f03fccff3331
noncomputable def c1296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1296tll c1296tlr
noncomputable def c1296trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc308ccd3f340c20c3730dcfc4ff13034f0d
noncomputable def c1296trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f3fe0f0f3c303fb0fe0f0b3c23f083fe
noncomputable def c1296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1296trl c1296trr
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1296t⟩
theorem c1296tll_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tll.values = true := by
  decide +kernel
theorem c1296tlr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tlr.values = true := by
  decide +kernel
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1296tll c1296tlr (by decide +kernel) c1296tll_closed c1296tlr_closed
theorem c1296trl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296trl.values = true := by
  decide +kernel
theorem c1296trr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296trr.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1296trl c1296trr (by decide +kernel) c1296trl_closed c1296trr_closed
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 572975457
noncomputable def c1297tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f0c0f333c03c30f000c3030ccc03f0
noncomputable def c1297tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc4cf10fc73f13cc40f10ff33fc30c70f1
noncomputable def c1297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1297tll c1297tlr
noncomputable def c1297trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf83c2cf08fc20c0b3023c34ccd3f34f02
noncomputable def c1297trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cff80c303fb0fe0ffb0c3
noncomputable def c1297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1297trl c1297trr
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1297t⟩
theorem c1297tll_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tll.values = true := by
  decide +kernel
theorem c1297tlr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tlr.values = true := by
  decide +kernel
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1297tll c1297tlr (by decide +kernel) c1297tll_closed c1297tlr_closed
theorem c1297trl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297trl.values = true := by
  decide +kernel
theorem c1297trr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297trr.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1297trl c1297trr (by decide +kernel) c1297trl_closed c1297trr_closed
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 636975457
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f10f3c400fc033f000f133cc0c3f0000c0c030330c0cff0
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c00030300c0f0300f0803fe0c0343c0d0fc340ffe
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 828975457
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d0cf3430f1cc3c4300d303f3c0fc000c0c030003f000f1
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff330ffbc3fefcf3403c200ff80ff3
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 1084975457
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc4cf10fc40f1cff0c31c3c70fcc0f00fccfc0030c0c03f03fc03fc
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f30ff80fec3fb3fecf08fcd0f083cd3034ccdcf34fc2
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 1148975457
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff133c40f1c3c43f1cff30fc0ff303c00c303003f0c31
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f33f083c2cf0b3cd33343cd3f340fe
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 1212975457
noncomputable def c1302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c4c0d30c40f1c3c70fc0ff303c00c303003f33fc
noncomputable def c1302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcc3fecff83f33f080fe3f343c2cf0b0fe
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1302t⟩
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  decide +kernel
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 1276975457
noncomputable def c1303t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30c03403c200ff800f1000c0c030003f030f1
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1303t⟩
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  decide +kernel
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 3852983457
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c70fc00c303c03f3031
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0cec33b3c20008cc20f08fc2
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 92983457
noncomputable def c1305tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303c03f30fc0fc33f000c00f0c3c003c
noncomputable def c1305tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd0fc73f13fc40f100c703130c70f1
noncomputable def c1305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1305tll c1305tlr
noncomputable def c1305trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308fcd030b0c233343cd30340cdc3373cd
noncomputable def c1305trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cf38303cc0f0cecf08fc203383ce
noncomputable def c1305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1305trl c1305trr
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1305t⟩
theorem c1305tll_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tll.values = true := by
  decide +kernel
theorem c1305tlr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tlr.values = true := by
  decide +kernel
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1305tll c1305tlr (by decide +kernel) c1305tll_closed c1305tlr_closed
theorem c1305trl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305trl.values = true := by
  decide +kernel
theorem c1305trr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305trr.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1305trl c1305trr (by decide +kernel) c1305trl_closed c1305trr_closed
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 156983457
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d30c40f1c3c70fc00c303c03f3031
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c0ce0f0b3c23f0b0ce
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 220983457
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3034c3103c70f103f30fc00c003cc0f3031
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0ce0c0f303cf08fc2c308cc20f080ce
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 412983457
noncomputable def c1308tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff003103f30fc0ff303c0cf0c3000c303000f333c
noncomputable def c1308tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff10034cf10fc73f13cc40f130c4331ccc70f1
noncomputable def c1308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1308tll c1308tlr
noncomputable def c1308trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd0308ccd0f373cd3c340cd303430dcc370cd
noncomputable def c1308trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0c3cecf383033f080ce33083c2cf0b0ce
noncomputable def c1308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1308trl c1308trr
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1308t⟩
theorem c1308tll_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tll.values = true := by
  decide +kernel
theorem c1308tlr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tlr.values = true := by
  decide +kernel
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1308tll c1308tlr (by decide +kernel) c1308tll_closed c1308tlr_closed
theorem c1308trl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308trl.values = true := by
  decide +kernel
theorem c1308trr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308trr.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1308trl c1308trr (by decide +kernel) c1308trl_closed c1308trr_closed
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 476983457
noncomputable def c1309tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c70fc0ff33fc0cf333c00c003cc0f00fc
noncomputable def c1309tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0343f1cfc4ff103c70f10cc73313cc4cf1
noncomputable def c1309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1309tll c1309tlr
noncomputable def c1309trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3083cdcf34fcd03370cd0c3730d3c34ccd
noncomputable def c1309trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f3ce0c0f303033b0ce0f0b3c23f083ce
noncomputable def c1309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1309trl c1309trr
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1309t⟩
theorem c1309tll_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tll.values = true := by
  decide +kernel
theorem c1309tlr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tlr.values = true := by
  decide +kernel
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1309tll c1309tlr (by decide +kernel) c1309tll_closed c1309tlr_closed
theorem c1309trl_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309trl.values = true := by
  decide +kernel
theorem c1309trr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309trr.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1309trl c1309trr (by decide +kernel) c1309trl_closed c1309trr_closed
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 540983457
noncomputable def c1310tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc70310ff00fcc3f33fc0cf003cc0f033000c3030ccc333c
noncomputable def c1310tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0d0c3400dcfc4ff1c0370f133c4f310cc733103c43f1
noncomputable def c1310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1310tll c1310tlr
noncomputable def c1310trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33083c2030b002300b0c23f343cdcf370cd3c340cd3334002
noncomputable def c1310trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33033c0cc03000f0030c0f0ce0f3b00e3f0800e033b3ce
noncomputable def c1310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1310trl c1310trr
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1310t⟩
theorem c1310tll_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tll.values = true := by
  decide +kernel
theorem c1310tlr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tlr.values = true := by
  decide +kernel
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1310tll c1310tlr (by decide +kernel) c1310tll_closed c1310tlr_closed
theorem c1310trl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310trl.values = true := by
  decide +kernel
theorem c1310trr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310trr.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1310trl c1310trr (by decide +kernel) c1310trl_closed c1310trr_closed
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 732983457
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd0034c0d03c703130c70f1c3f303c03f3cf000c0cf000f0031
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccccf33c338fc203383330f0b0c23308fcd0f373cd030b3c2
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 860983457
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33080f1c3c4c0dc3f303100c303c03f0c31
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33ff080ce0f0b3c23f0b0ce
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 1052983457
noncomputable def c1313tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fcccf00fcc3f003cc0f30f000c00f033c033c
noncomputable def c1313tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc70f133c43f1ccc4f31c0c4c310cc40f1
noncomputable def c1313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1313tll c1313tlr
noncomputable def c1313trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f340c233343cdcf34f0d033430dc034c0dcc370cd
noncomputable def c1313trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333ccc3cecf383333f080ce33083c2cf0b0ce
noncomputable def c1313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1313trl c1313trr
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1313t⟩
theorem c1313tll_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tll.values = true := by
  decide +kernel
theorem c1313tlr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tlr.values = true := by
  decide +kernel
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1313tll c1313tlr (by decide +kernel) c1313tll_closed c1313tlr_closed
theorem c1313trl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313trl.values = true := by
  decide +kernel
theorem c1313trr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313trr.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1313trl c1313trr (by decide +kernel) c1313trl_closed c1313trr_closed
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 1116983457
noncomputable def c1314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c70fc0ff33fc0cf333c00c003cc0f00fc
noncomputable def c1314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0343f1cfc4ff103c70f10cc73313cc4cf1
noncomputable def c1314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1314tll c1314tlr
noncomputable def c1314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3083cdcf34fcd03370cd0c3730d3c34ccd
noncomputable def c1314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3ce0ccf333033b0ce0f0b3c23f083ce
noncomputable def c1314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1314trl c1314trr
noncomputable def c1314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1314tl c1314tr
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1314t⟩
theorem c1314tll_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tll.values = true := by
  decide +kernel
theorem c1314tlr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tlr.values = true := by
  decide +kernel
theorem c1314tl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1314tll c1314tlr (by decide +kernel) c1314tll_closed c1314tlr_closed
theorem c1314trl_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314trl.values = true := by
  decide +kernel
theorem c1314trr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314trr.values = true := by
  decide +kernel
theorem c1314tr_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1314trl c1314trr (by decide +kernel) c1314trl_closed c1314trr_closed
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1314tl c1314tr (by decide +kernel) c1314tl_closed c1314tr_closed
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 1180983457
noncomputable def c1315tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c70fc0ff33fc0cf333c00c003cc0f00fc
noncomputable def c1315tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0343f1cfc4ff103c70f10cc73313cc4cf1
noncomputable def c1315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1315tll c1315tlr
noncomputable def c1315trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3083cdcf34fcd03370cd0c3730d3c34ccd
noncomputable def c1315trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf3ce0ccf333033b0ce0f0b3c23f083ce
noncomputable def c1315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1315trl c1315trr
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1315t⟩
theorem c1315tll_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tll.values = true := by
  decide +kernel
theorem c1315tlr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tlr.values = true := by
  decide +kernel
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1315tll c1315tlr (by decide +kernel) c1315tll_closed c1315tlr_closed
theorem c1315trl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315trl.values = true := by
  decide +kernel
theorem c1315trr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315trr.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1315trl c1315trr (by decide +kernel) c1315trl_closed c1315trr_closed
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 3884983457
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c70fc00c303c03f3031
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3fb3c2c008cc20f08fc2
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 124983457
noncomputable def c1317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d30c40f1c3c70fc00c303c03f3031
noncomputable def c1317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fe0f0b3c23f0b0fe
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1317t⟩
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  decide +kernel
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 188983457
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x34c0d30c40f1c3c70fc00c703c00c003c03f3031
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc303fb0fe0f0c3c2cf0b0c2c3340c23308fc2
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 252983457
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d30c40f1c3c70fc00c303c03f3031
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0fe0f0b3c23f0b0fe
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 444983457
noncomputable def c1320tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fcccf00fcc3f003cc0f333000c03303cc033c
noncomputable def c1320tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc70f133c43f1ccc4f31c0c4c310cc40f1
noncomputable def c1320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1320tll c1320tlr
noncomputable def c1320trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f340c233343cdcf34f0d033430dc034c0dcc370cd
noncomputable def c1320trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c3fecff83c33f080fe33083c2cf0b0fe
noncomputable def c1320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1320trl c1320trr
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1320t⟩
theorem c1320tll_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tll.values = true := by
  decide +kernel
theorem c1320tlr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tlr.values = true := by
  decide +kernel
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1320tll c1320tlr (by decide +kernel) c1320tll_closed c1320tlr_closed
theorem c1320trl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320trl.values = true := by
  decide +kernel
theorem c1320trr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320trr.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1320trl c1320trr (by decide +kernel) c1320trl_closed c1320trr_closed
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 508983457
noncomputable def c1321tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c70fc0ff33fc0cf333c00c003cc0f00fc
noncomputable def c1321tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0343f1cfc4ff103c70f10cc73313cc4cf1
noncomputable def c1321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1321tll c1321tlr
noncomputable def c1321trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3083cdcf34fcd03370cd0c3730d3c34ccd
noncomputable def c1321trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f3fe0f0f3c303fb0fe0f0b3c23f083fe
noncomputable def c1321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1321trl c1321trr
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1321t⟩
theorem c1321tll_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tll.values = true := by
  decide +kernel
theorem c1321tlr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tlr.values = true := by
  decide +kernel
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1321tll c1321tlr (by decide +kernel) c1321tll_closed c1321tlr_closed
theorem c1321trl_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321trl.values = true := by
  decide +kernel
theorem c1321trr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321trr.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1321trl c1321trr (by decide +kernel) c1321trl_closed c1321trr_closed
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 572983457
noncomputable def c1322tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff0031c3f333c03f03fcc0f33f000f30f000c00f00fc033c
noncomputable def c1322tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303430d00373f13fc700d33c40f1c3c733130c43313cc43f1
noncomputable def c1322tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1322tll c1322tlr
noncomputable def c1322trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33083c2030b3023c0b0c23f343cdcf370cd3c340cd3334302
noncomputable def c1322trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0ccc3030f0c30f0f0fe0ffb33e3f0833e03fb3fe
noncomputable def c1322tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1322trl c1322trr
noncomputable def c1322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1322tl c1322tr
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1322t⟩
theorem c1322tll_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tll.values = true := by
  decide +kernel
theorem c1322tlr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tlr.values = true := by
  decide +kernel
theorem c1322tl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1322tll c1322tlr (by decide +kernel) c1322tll_closed c1322tlr_closed
theorem c1322trl_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322trl.values = true := by
  decide +kernel
theorem c1322trr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322trr.values = true := by
  decide +kernel
theorem c1322tr_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1322trl c1322trr (by decide +kernel) c1322trl_closed c1322trr_closed
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1322tl c1322tr (by decide +kernel) c1322tl_closed c1322tr_closed
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 764983457
noncomputable def c1323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0d30c40f1c3c4cfcf3f00fc00c303cc3f3031
noncomputable def c1323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0fe0fcf3f33f0bfc2f3083c2cf080fe
noncomputable def c1323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1323tl c1323tr
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1323t⟩
theorem c1323tl_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tl.values = true := by
  decide +kernel
theorem c1323tr_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323tr.values = true := by
  decide +kernel
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1323tl c1323tr (by decide +kernel) c1323tl_closed c1323tr_closed
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 828983457
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdc0340f1c3c4c0dc0c70fc00c703c00c003c03f0c31
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f303fb0fecfcf3c23f0bcc2c308cc20f0bfc2
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 1084983457
noncomputable def c1325tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc3fc003c00c03f0cfc303c
noncomputable def c1325tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dcfc4ff100370f1c0c4c3103c43f1
noncomputable def c1325tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1325tll c1325tlr
noncomputable def c1325trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc23f340c2c3083cd03370cd33373cd
noncomputable def c1325trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cff83f3cfcf0fecf08fc203f83fe
noncomputable def c1325tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1325trl c1325trr
noncomputable def c1325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1325tl c1325tr
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1325t⟩
theorem c1325tll_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tll.values = true := by
  decide +kernel
theorem c1325tlr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tlr.values = true := by
  decide +kernel
theorem c1325tl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1325tll c1325tlr (by decide +kernel) c1325tll_closed c1325tlr_closed
theorem c1325trl_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325trl.values = true := by
  decide +kernel
theorem c1325trr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325trr.values = true := by
  decide +kernel
theorem c1325tr_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1325trl c1325trr (by decide +kernel) c1325trl_closed c1325trr_closed
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1325tl c1325tr (by decide +kernel) c1325tl_closed c1325tr_closed
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 1148983457
noncomputable def c1326tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30310ff33fc00c40fc00c003cc0f30fc
noncomputable def c1326tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303400dc0373f103c70f10fc4ff1
noncomputable def c1326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c1326tll c1326tlr
noncomputable def c1326trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2030b0c2330b3cdc334ccd0f34fcd
noncomputable def c1326trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc3fe3f080fec3fb3fe
noncomputable def c1326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1326trl c1326trr
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1326t⟩
theorem c1326tll_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tll.values = true := by
  decide +kernel
theorem c1326tlr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tlr.values = true := by
  decide +kernel
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c1326tll c1326tlr (by decide +kernel) c1326tll_closed c1326tlr_closed
theorem c1326trl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326trl.values = true := by
  decide +kernel
theorem c1326trr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326trr.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1326trl c1326trr (by decide +kernel) c1326trl_closed c1326trr_closed
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 1212983457
noncomputable def c1327tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc43fccff00fc00c003cc0f30fc
noncomputable def c1327tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc334c0d033400d30c40f1c3c700d
noncomputable def c1327tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1327tll c1327tlr
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcc3fe03fb0fecffb3c233083c203083cdcf34fcdc308fc2
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1327t⟩
theorem c1327tll_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tll.values = true := by
  decide +kernel
theorem c1327tlr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tlr.values = true := by
  decide +kernel
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1327tll c1327tlr (by decide +kernel) c1327tll_closed c1327tlr_closed
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 191457
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0b0020f0b3c203c70f100c00fcc3f0c0d
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 64199457
noncomputable def c1329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c3c2cf08fc203c70f100c00fcc3f0c0d
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1329t⟩
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  decide +kernel
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 131399457
noncomputable def c1330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c70fc00c003c03f0031
noncomputable def c1330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0cec33b3c2030b0c20f08fc2
noncomputable def c1330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1330tl c1330tr
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1330t⟩
theorem c1330tl_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tl.values = true := by
  decide +kernel
theorem c1330tr_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330tr.values = true := by
  decide +kernel
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1330tl c1330tr (by decide +kernel) c1330tl_closed c1330tr_closed
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 134599457
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd30c40f1c3c70fc00c003c03f0031
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003033b0ce000f3c2030b0c20f08fc2
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 137799457
noncomputable def c1332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d30c40f1c3c70fc00c003c03f0031
noncomputable def c1332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300380cec33b3c2030b0c20f08fc2
noncomputable def c1332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1332tl c1332tr
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1332t⟩
theorem c1332tl_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tl.values = true := by
  decide +kernel
theorem c1332tr_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332tr.values = true := by
  decide +kernel
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1332tl c1332tr (by decide +kernel) c1332tl_closed c1332tr_closed
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 150599457
noncomputable def c1333tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ea40000281000c5ab1f300034eac7cc000d5ab1f30cf800ac7cc00000000601eab0000794000c000de50003326c7cc
noncomputable def c1333tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19e02d6ac5f078005ab1019f564eac40004eac9990000000ca04067800050d0000c9b266400056ac999
noncomputable def c1333tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470892081793) c1333tll c1333tlr
noncomputable def c1333trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf50005b2200000194c080004d933020001564cc0806796ac9c1019e5ad6ac4067ceb5ab1019f5ad6ac4cf500ac9d9
noncomputable def c1333trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x33d4000100c0034eb563e000d5ad58f8003327563e7aac00158f8003559363e33e002d58f800316b563e
noncomputable def c1333tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27805693994) c1333trl c1333trr
noncomputable def c1333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27835980465) c1333tl c1333tr
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2b5aceb52d6ac9d405ad593ad593ab0b56326c015800140018000), (unpackWindows 6 3 5 0x1eab19f0019e67a80030000), c1333t⟩
theorem c1333tll_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tll.values = true := by
  decide +kernel
theorem c1333tlr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tlr.values = true := by
  decide +kernel
theorem c1333tl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470892081793) c1333tll c1333tlr (by decide +kernel) c1333tll_closed c1333tlr_closed
theorem c1333trl_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trl.values = true := by
  decide +kernel
theorem c1333trr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333trr.values = true := by
  decide +kernel
theorem c1333tr_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27805693994) c1333trl c1333trr (by decide +kernel) c1333trl_closed c1333trr_closed
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 2) c1333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27835980465) c1333tl c1333tr (by decide +kernel) c1333tl_closed c1333tr_closed
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 156999457
noncomputable def c1334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3080f1c3c4c0dc3f003100c003c03f0c31
noncomputable def c1334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c00c303cc0c0ce0f0b3c23f0b0ce
noncomputable def c1334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1334tl c1334tr
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1334t⟩
theorem c1334tl_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tl.values = true := by
  decide +kernel
theorem c1334tr_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334tr.values = true := by
  decide +kernel
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1334tl c1334tr (by decide +kernel) c1334tl_closed c1334tr_closed
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 163399457
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c403130c7c31f0f00fc00c003c30f30fc
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec00c0fec3f8cfecf08fc2030b0c20f0bfc2
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 166599457
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c70fc00c003c03f0031
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3fb3c2030b0c20f08fc2
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 169799457
noncomputable def c1337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c2f0080c2f3c70f133c4c0d30c70fc00c403c00c303003f00f1
noncomputable def c1337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffb003cffbcfe0ff8ffec3fbc3e03fbfc2cf08fc230f8cfe
noncomputable def c1337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1337tl c1337tr
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1337t⟩
theorem c1337tl_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tl.values = true := by
  decide +kernel
theorem c1337tr_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337tr.values = true := by
  decide +kernel
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1337tl c1337tr (by decide +kernel) c1337tl_closed c1337tr_closed
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 185799457
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c4c3103c70fc00c003c03f0031
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3fb3c2030b0c20f08fc2
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 192199457
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc2c00c0020f0b3c203c70f100c00fcc3f0c0d
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 256199457
noncomputable def c1340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00c3c2cf08fc203c70f100c00fcc3f0c0d
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1340t⟩
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  decide +kernel
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 1664199457
noncomputable def c1341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03343c2c00c0f100c0c3003f0c0d
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  decide +kernel
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 4224199457
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0020f0b00303c4c0d00c0c3003f00cd
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 5504199457
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c2000f00303c4c0d00c0c3003f00cd
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 8064199457
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03343c2c00c0f100c0c3003f0c0d
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 10624199457
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0020f0b00303c4c0d00c0c3003f00cd
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 11904199457
noncomputable def c1346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c2000f00303c4c0d00c0c3003f00cd
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1346t⟩
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  decide +kernel
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 14464199457
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03343c2c00c0f100c0c3003f0c0d
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 20864199457
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130340fc0ff00f133c03f000c0c3003c0ff0
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff0f0b00333343cd3f3403f
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 22144199457
noncomputable def c1349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03343c2c00c0f100c0c3003f0c0d
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1349t⟩
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  decide +kernel
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
