import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part181
noncomputable def c1231M : Machine 4 := unpackMachine4 5243845217
noncomputable def c1231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000c0fec3fb00fffcb3f23fcb0f100c00f10fc8c3e
noncomputable def c1231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1231t⟩
theorem c1231t_closed : every (GhostNGram.checkLocal c1231M c1231S 1) c1231t.values = true := by
  decide +kernel
noncomputable def c1231 : VerifiedNonhalting4 := ⟨c1231M,
  GhostNGram.check_neverHalts c1231M c1231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1231t_closed)⟩
noncomputable def c1232M : Machine 4 := unpackMachine4 5307845217
noncomputable def c1232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c83f2cfc80f100c0031c0c70f1
noncomputable def c1232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c00330f80fec3fbc03
noncomputable def c1232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1232tl c1232tr
noncomputable def c1232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1232t⟩
theorem c1232tl_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tl.values = true := by
  decide +kernel
theorem c1232tr_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232tr.values = true := by
  decide +kernel
theorem c1232t_closed : every (GhostNGram.checkLocal c1232M c1232S 1) c1232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1232tl c1232tr (by decide +kernel) c1232tl_closed c1232tr_closed
noncomputable def c1232 : VerifiedNonhalting4 := ⟨c1232M,
  GhostNGram.check_neverHalts c1232M c1232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1232t_closed)⟩
noncomputable def c1233M : Machine 4 := unpackMachine4 5563845217
noncomputable def c1233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfe03fb0fe30f8ff2ffcbc3e0fc8cf1f3c40f100c3030c3c73f2
noncomputable def c1233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c003003cffe0ffb3fefff80cf
noncomputable def c1233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1233tl c1233tr
noncomputable def c1233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1233t⟩
theorem c1233tl_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tl.values = true := by
  decide +kernel
theorem c1233tr_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233tr.values = true := by
  decide +kernel
theorem c1233t_closed : every (GhostNGram.checkLocal c1233M c1233S 1) c1233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1233tl c1233tr (by decide +kernel) c1233tl_closed c1233tr_closed
noncomputable def c1233 : VerifiedNonhalting4 := ⟨c1233M,
  GhostNGram.check_neverHalts c1233M c1233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1233t_closed)⟩
noncomputable def c1234M : Machine 4 := unpackMachine4 5883861217
noncomputable def c1234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340f1c3c7c3000c0c3000c400d
noncomputable def c1234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00cfc33c03cc3e03f8ff20fcb3f2ffcb0fe
noncomputable def c1234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1234tl c1234tr
noncomputable def c1234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1234t⟩
theorem c1234tl_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tl.values = true := by
  decide +kernel
theorem c1234tr_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234tr.values = true := by
  decide +kernel
theorem c1234t_closed : every (GhostNGram.checkLocal c1234M c1234S 1) c1234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1234tl c1234tr (by decide +kernel) c1234tl_closed c1234tr_closed
noncomputable def c1234 : VerifiedNonhalting4 := ⟨c1234M,
  GhostNGram.check_neverHalts c1234M c1234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1234t_closed)⟩
noncomputable def c1235M : Machine 4 := unpackMachine4 5883869217
noncomputable def c1235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc80f2c3c83f2c3c40cd00c0c3003c70cd
noncomputable def c1235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f00f303cccfc3f803300f8c3e03fb033
noncomputable def c1235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1235tl c1235tr
noncomputable def c1235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1235t⟩
theorem c1235tl_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tl.values = true := by
  decide +kernel
theorem c1235tr_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235tr.values = true := by
  decide +kernel
theorem c1235t_closed : every (GhostNGram.checkLocal c1235M c1235S 1) c1235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1235tl c1235tr (by decide +kernel) c1235tl_closed c1235tr_closed
noncomputable def c1235 : VerifiedNonhalting4 := ⟨c1235M,
  GhostNGram.check_neverHalts c1235M c1235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1235t_closed)⟩
noncomputable def c1236M : Machine 4 := unpackMachine4 5883877217
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c3343f2cfcb0f100c0c3003c40cd
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c03330f80fec3f800f
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 5883901217
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2c3c40cdc334f31fcc433100c0c30ccc40f1
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc0cf00ff03c0fec3fbff2cfc8ff230f8033
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 5883941217
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40f1c3c7c3000c0c30f0c4c3d
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00cfc33c03cc3e03f8ff20fcb3f2ffcb0fe
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 5883949217
noncomputable def c1239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0fd0fcb0f100c0c3003c40fd
noncomputable def c1239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333f0feffc8c3e03f8033
noncomputable def c1239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1239tl c1239tr
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1239t⟩
theorem c1239tl_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tl.values = true := by
  decide +kernel
theorem c1239tr_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239tr.values = true := by
  decide +kernel
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 1) c1239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1239tl c1239tr (by decide +kernel) c1239tl_closed c1239tr_closed
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 5883957217
noncomputable def c1240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c3f43f2cfcb0f100c0c3003c40fd
noncomputable def c1240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c03330f80fec3fb033
noncomputable def c1240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1240tl c1240tr
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1240t⟩
theorem c1240tl_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tl.values = true := by
  decide +kernel
theorem c1240tr_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240tr.values = true := by
  decide +kernel
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1240tl c1240tr (by decide +kernel) c1240tl_closed c1240tr_closed
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 5883973217
noncomputable def c1241tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1f0fc000f1c03c703f0000c0303000fc0c3f0
noncomputable def c1241tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f7fff1003f73ff133fc7cff10ffc4fff1
noncomputable def c1241tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c1241tlll c1241tllr
noncomputable def c1241tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc8cff2f3fc80ff2c0fc8c3f2f0fcb0ff2
noncomputable def c1241tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff833feccff800fe3ffcbfff20c0fb00fe
noncomputable def c1241tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1241tlrl c1241tlrr
noncomputable def c1241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1241tll c1241tlr
noncomputable def c1241trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffb3ffe3fffbcffe03ffb0ffe33ff83ffe
noncomputable def c1241trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033f00cf3033cc00fc00cc000fc003c00cf
noncomputable def c1241trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1241trll c1241trlr
noncomputable def c1241trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3c33cfccf3cc3cfcc33c03cfc0f3fc3cf
noncomputable def c1241trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3f3fcf3ff3fcfcf03f3f0fcf33f3c3fcf
noncomputable def c1241trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259023) c1241trrl c1241trrr
noncomputable def c1241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12495) c1241trl c1241trr
noncomputable def c1241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c1241tl c1241tr
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1241t⟩
theorem c1241tlll_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tlll.values = true := by
  decide +kernel
theorem c1241tllr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tllr.values = true := by
  decide +kernel
theorem c1241tll_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c1241tlll c1241tllr (by decide +kernel) c1241tlll_closed c1241tllr_closed
theorem c1241tlrl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tlrl.values = true := by
  decide +kernel
theorem c1241tlrr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tlrr.values = true := by
  decide +kernel
theorem c1241tlr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1241tlrl c1241tlrr (by decide +kernel) c1241tlrl_closed c1241tlrr_closed
theorem c1241tl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1241tll c1241tlr (by decide +kernel) c1241tll_closed c1241tlr_closed
theorem c1241trll_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trll.values = true := by
  decide +kernel
theorem c1241trlr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trlr.values = true := by
  decide +kernel
theorem c1241trl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1241trll c1241trlr (by decide +kernel) c1241trll_closed c1241trlr_closed
theorem c1241trrl_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trrl.values = true := by
  decide +kernel
theorem c1241trrr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trrr.values = true := by
  decide +kernel
theorem c1241trr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259023) c1241trrl c1241trrr (by decide +kernel) c1241trrl_closed c1241trrr_closed
theorem c1241tr_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12495) c1241trl c1241trr (by decide +kernel) c1241trl_closed c1241trr_closed
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c1241tl c1241tr (by decide +kernel) c1241tl_closed c1241tr_closed
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 5883981217
noncomputable def c1242tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c0c3003c43f1
noncomputable def c1242tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f8c3e03f8ff2c3f43f2cfcbff2
noncomputable def c1242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1242tll c1242tlr
noncomputable def c1242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f00f00cc00f3ffbcfe0ffb3fefff80cf
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1242t⟩
theorem c1242tll_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tll.values = true := by
  decide +kernel
theorem c1242tlr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tlr.values = true := by
  decide +kernel
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1242tll c1242tlr (by decide +kernel) c1242tll_closed c1242tlr_closed
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242tr.values = true := by
  decide +kernel
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 1) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 5883989217
noncomputable def c1243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0fd0fcb0f100c0c3003c40fd
noncomputable def c1243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333f0feffc8c3e03f8033
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1243t⟩
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tl.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243tr.values = true := by
  decide +kernel
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 1) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 5947845217
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f0c83f2cfc80f100c0c31f0c70f1
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c03330f80fec3fbc33
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 6203845217
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f8c3e03f8ff20fcb3f2ffc8ff10fc73f103c403003c30f0c3c7ff1
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f00f00cc00f3ffbcfe0ffb3fefff80cf
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 1) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 7739845257
noncomputable def c1246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30f80fe03c40300c303f2
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1246t⟩
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 1) c1246t.values = true := by
  decide +kernel
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 7867845277
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3203cb0f1c0c40f100cb30c3c3300c00c000c0c33f0c
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf300fc03303cc3e03f8ff20fcb3f2ffcb0fe
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 7995845277
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80f1c3c40320c3330c00c000cc030f0c
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f003300cc0f03fb0fecfc8ff230f8003
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 8507845277
noncomputable def c1249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccff0ccc0f03f83f230f8c33f0c80f100c830c00c000cf0c40f2
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1249t⟩
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  decide +kernel
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 8251845357
noncomputable def c1250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30cccff00cf3e03fbf030fc8c323cc803100c030c03c4c3e
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1250t⟩
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  decide +kernel
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 8315845357
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c323cc803100c000c0c300f1
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0f3c3ff033cf80fef00fcc3
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 8571845357
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe3c3f8303e00fc80ff2fc0f800f10ccc80f0c000c0030c030c43f32
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3cfff33c3ccf3f30c33c3ffe3fffbf3fe0cff8f3fe03ffbfffe
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 2) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 8891845357
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3cc83f230f80f100c030c00c4c32
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc3333f83fe3ffbf33
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 8955845357
noncomputable def c1254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fff3333ff3303fbc33f3ccc3e3cc83f203c40300c3003130c8f3e
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1254t⟩
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  decide +kernel
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 7995845377
noncomputable def c1255tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c70f133c7f0ccc30f0c03c7c0cc030c0cccc0030c0c0330003030c
noncomputable def c1255tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0f803e3fcbff2c0f83f233cbcf203cb03230cbc32c3cb3f2
noncomputable def c1255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1255tll c1255tlr
noncomputable def c1255trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3033c0fc03c00cc030c0fffecff8ffef3f80fec3f8cfe0ff8003
noncomputable def c1255trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333ff0f033fccf0c3cc0ff03f3c3c30c3c3003cf0f
noncomputable def c1255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1255trl c1255trr
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1255t⟩
theorem c1255tll_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tll.values = true := by
  decide +kernel
theorem c1255tlr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tlr.values = true := by
  decide +kernel
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1255tll c1255tlr (by decide +kernel) c1255tll_closed c1255tlr_closed
theorem c1255trl_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255trl.values = true := by
  decide +kernel
theorem c1255trr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255trr.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1255trl c1255trr (by decide +kernel) c1255trl_closed c1255trr_closed
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 1) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 8507845377
noncomputable def c1256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03e003f80ff2030c803f20c0f8f0f13cfc40f0c000c0030c003c4fff1
noncomputable def c1256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c3f33ffff833330c33c0ffe0fff8f3fefc3f833fefcff8fffe
noncomputable def c1256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1256tl c1256tr
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1256t⟩
theorem c1256tl_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tl.values = true := by
  decide +kernel
theorem c1256tr_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256tr.values = true := by
  decide +kernel
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 2) c1256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1256tl c1256tr (by decide +kernel) c1256tl_closed c1256tr_closed
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 7867845397
noncomputable def c1257t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00f0c33c0c030c0f800fe0003c00f10c3c8030c000c0300c00cc403f2
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1257t⟩
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 2) c1257t.values = true := by
  decide +kernel
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 7931845397
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf0003cf00f0300c303e003f830c300fc803320c3c8030c000c0300c003c4c03e
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 2) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 8507845397
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0cbf032fc0c43331003c7f00c00c30300c000c0000c3c0303031
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00f0c33c000f0c03cf00f000cff03300fc8303e003f80c33
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 2) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 8571845397
noncomputable def c1260tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323c33f0c03c7c0c00c000c303030c
noncomputable def c1260tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cf83f23ccbf32f3cbff2
noncomputable def c1260tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1260tll c1260tlr
noncomputable def c1260trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300cfc33fcccffe33fbcfe0ffbffe
noncomputable def c1260trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f003cc0ff03cccf
noncomputable def c1260tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1260trl c1260trr
noncomputable def c1260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1260tl c1260tr
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1260t⟩
theorem c1260tll_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tll.values = true := by
  decide +kernel
theorem c1260tlr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tlr.values = true := by
  decide +kernel
theorem c1260tl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1260tll c1260tlr (by decide +kernel) c1260tll_closed c1260tlr_closed
theorem c1260trl_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260trl.values = true := by
  decide +kernel
theorem c1260trr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260trr.values = true := by
  decide +kernel
theorem c1260tr_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1260trl c1260trr (by decide +kernel) c1260trl_closed c1260trr_closed
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 1) c1260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1260tl c1260tr (by decide +kernel) c1260tl_closed c1260tr_closed
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 8635845397
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83f230f8f3ef03030c00c000c30300f1
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0ff03ff0ffccfcf330cfc333ccc00f
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 1) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 7739845457
noncomputable def c1262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fffe333c3fe33fbcfe3ffbc3e0fc8c3e33c40300cf00f13fc40fe
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1262t⟩
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 1) c1262t.values = true := by
  decide +kernel
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 7867845477
noncomputable def c1263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc32c0c40f1c3c733c3cf3c3c00c0c3c0cf3f3c
noncomputable def c1263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc3fbc03f03fff230fb3f2f3c83f23fc80fe
noncomputable def c1263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1263tl c1263tr
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1263t⟩
theorem c1263tl_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tl.values = true := by
  decide +kernel
theorem c1263tr_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263tr.values = true := by
  decide +kernel
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 1) c1263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1263tl c1263tr (by decide +kernel) c1263tl_closed c1263tr_closed
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 7995845477
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203c70f1f0cb33c3cf3c3c00c0c3c0cf3f3c
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc00fc03f03c0fec3fbff2cfc8ff230f8003
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 1) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 8315845477
noncomputable def c1265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc0ff03c0fe0fc8c3ef00fc3203c4c32f0f003000f0c3c0cf0cf2
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1265t⟩
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 1) c1265t.values = true := by
  decide +kernel
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 8507845477
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03cccf03f83f230fbc33f0cbc3103c7c3c00c0c3c0cf0cf2
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 8955845477
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbf3c03c433c00c0c3cf0f0f3c
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333c0fef3c83f230fbc33
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 1) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 8187845597
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333ff0f033c0c33cf80fef03c3f203c4cf20cf00300cc0c3c0cc4c3e
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 1) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 9019861217
noncomputable def c1269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf30f80fe0c3403003c43f2
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1269t⟩
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 1) c1269t.values = true := by
  decide +kernel
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 9083869217
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20c3403203c8cf100c303003c400d
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3fef0f80fe33f8c03
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 9723869217
noncomputable def c1271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c80f2333730d3c34032303400dc0340f100c3c30c3c430d
noncomputable def c1271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc3f8c33f03f03e30fb3f233c83f23fc80fe
noncomputable def c1271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1271tl c1271tr
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1271t⟩
theorem c1271tl_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tl.values = true := by
  decide +kernel
theorem c1271tr_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271tr.values = true := by
  decide +kernel
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1271tl c1271tr (by decide +kernel) c1271tl_closed c1271tr_closed
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 9083909217
noncomputable def c1272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8c3e3fc430d00cb3f003c733000c3030c3c0cf1
noncomputable def c1272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcffff8c033c0fcfe0ff80fe3cfbf3e33f8ffe
noncomputable def c1272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1272tl c1272tr
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1272t⟩
theorem c1272tl_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tl.values = true := by
  decide +kernel
theorem c1272tr_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272tr.values = true := by
  decide +kernel
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1272tl c1272tr (by decide +kernel) c1272tl_closed c1272tr_closed
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 9723909217
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd00c800d0c34ccdf3c3ff000c3c30fcc00f1
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cf33303cf0f3cf80fe0fc8c3e0cf8c33
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 9019933477
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c433d0ff4cfc00c0cf03fc0ffc
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ffbffe333fcfef0f80fe33f83fe
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 9019933597
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33d03c4c3dfff3cfc3ff0331f0f0ff0ffc0cf000c3c30f3c0cfc
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cf30f83f23fc8ffd33f43fd33c80fe
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 9019941217
noncomputable def c1276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3fffe333c3fe33fbcfe3ffbc3e0fc8c3e3fc403003c4cf10cf40fe
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1276t⟩
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  decide +kernel
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 9083949217
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff2f3c83f2f0c8f3dfcf4cf2f0f7cf130f40f100c303033c433d
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc03f03fccf3ffbcfe0ff80fe30fbc3e33fbffe
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 9723949217
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff2f3c83f2f0c8cfdf3f4cf23cf7c3d0cf40f100c3c3030f7f3d
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc33f03fccf3ffbcfe0ff80fe30fbc3e33fbffe
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 11707845217
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fb30320c3c803f200cc400f1000c00031f00c43032
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33f300f3c03c030f0003fc00f0000cf0030300c300f
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 2) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 12283861217
noncomputable def c1280t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0c33c303e003f80c3300c340ccd000c03330003c403f2
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c1280t⟩
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 2) c1280t.values = true := by
  decide +kernel
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 12283901217
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0334cf20fc833100c0c303cc00f1
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30ffc3cc0f03f8033003fc0f
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 12283941217
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfe0c0fbf03e00fc83f3d033f40ff23ffc4f0f13cfc43f30000c03330003c4333d
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf03c3c0c3300c3c30cf3fff80ffe0fff8f3fefc3f833fefcffbfffe
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 2) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 12347845217
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fbf0323c3c803f20ccc400f1000c03031fc0c4f032
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf3c03ff00f00c3c000f000cff033030cc300f
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 2) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 14139845237
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8cf1f3c40f1cf33fccc3c7ccc03330ccc030030c0c000cf0303cc
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffffecff8ffe33ffcfec3f8cfef0f8ff2ffc8c3e03f83fe
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 14267845257
noncomputable def c1285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0333fc0feffc8c3ec3fb3f230c83f203c4030f033031c3c4ff2
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1285t⟩
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  decide +kernel
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 14331845257
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0c8c320fc80f100c3c0cc0c70f1
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ff0feffc8c3e03f8c03
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 14395845257
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff230c83f2cfc80f100c3c0cc0c70f1
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fc00330f80fec3fb003
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 14523845257
noncomputable def c1288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f130cb03100c0c0cf0300f1
noncomputable def c1288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fc0fe3fcbff230fb0fe
noncomputable def c1288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1288tl c1288tr
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1288t⟩
theorem c1288tl_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tl.values = true := by
  decide +kernel
theorem c1288tr_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288tr.values = true := by
  decide +kernel
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1288tl c1288tr (by decide +kernel) c1288tl_closed c1288tr_closed
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 14651845257
noncomputable def c1289t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fcf0030c3fc00fe0c0fb303ef03f8f3f2cc0c803f2f00c400303c033f00c003c7f3f2
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1289t⟩
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 2) c1289t.values = true := by
  decide +kernel
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 14907845257
noncomputable def c1290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4c32f0cbc3100c3c0cc0c40f1
noncomputable def c1290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fc0fe3fcbff230fb0fe
noncomputable def c1290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1290tl c1290tr
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1290t⟩
theorem c1290tl_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tl.values = true := by
  decide +kernel
theorem c1290tr_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290tr.values = true := by
  decide +kernel
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1290tl c1290tr (by decide +kernel) c1290tl_closed c1290tr_closed
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 14971845257
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c32f0c80f100c3c0cc0c70f1
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333fc0fe3fcbff230fb0fe
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 15035845257
noncomputable def c1292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fc0feffc8c3ec3fb3f230c83f203c4030f033031c3c4ff2
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1292t⟩
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  decide +kernel
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 15355845257
noncomputable def c1293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333fc0feffc8c3ec3fb3f230c83f203c4030f033031c3c4ff2
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1293t⟩
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  decide +kernel
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 14267845277
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0c8c320fc80f100c3c0cc0c70f1
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ff0feffc8c3e03f8c03
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 14331845277
noncomputable def c1295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff300ccff03fbff230fb0fecfcb0320fc80f100c3c0cc3c4ff2
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1295t⟩
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  decide +kernel
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 14395845277
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcb0f100c3c0c03c7032
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fc00330f80fec3fb003
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 14523845277
noncomputable def c1297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4032c0cbc0c00c000cc0300f1
noncomputable def c1297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fc0fe3fcbff230fb0fe
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1297t⟩
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tl.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297tr.values = true := by
  decide +kernel
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 1) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 14907845277
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cbc320fc80f100c3c0cf0c70f1
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ff0feffc8c3e03f8c33
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 14971845277
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbc320fcb0f100c3c0c03c7032
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ff0feffc8c3e03f8c33
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 15035845277
noncomputable def c1300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ff0fe30f80fe30ccff20fcb3f2c3c4030f0300f1c0cbff2
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1300t⟩
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  decide +kernel
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 15291845277
noncomputable def c1301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff03fbff230fb0fecfcb0320fc80f100c3c0cc3c4ff2
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1301t⟩
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  decide +kernel
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 15355845277
noncomputable def c1302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2c0c83f2cfc80f100c0c0cf0330f1
noncomputable def c1302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33fcc3330f80fec3f80ff
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1302t⟩
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  decide +kernel
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 14203845297
noncomputable def c1303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc3f8c3e03fb0033fc83f2cfc80f100c3c0cc3c7ff2
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1303t⟩
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  decide +kernel
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 14267845297
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c4c320fcb03100c3c0c00c40f1
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ff0feffc8c3e03fb003
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 14331845297
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0320fcb0f100c3c0c03c4032
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333ff0feffc8c3e03fb003
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 14395845297
noncomputable def c1306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cffc00ccffc3f8c3e03f80033fc83f2cfc80f100c3c0cc3c7ff2
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1306t⟩
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  decide +kernel
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 14907845297
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c7c320fcbc3100c3c0c30c40f1
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ff0feffc8c3e03fb033
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 14971845297
noncomputable def c1308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbc320fcb0f100c3c0c03c4c32
noncomputable def c1308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ff0feffc8c3e03fb033
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1308t⟩
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tl.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tr.values = true := by
  decide +kernel
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 15035845297
noncomputable def c1309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ff03303fb0fe30cfff2cfc8ff2c3c4030f0300f10fc8c3e
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1309t⟩
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  decide +kernel
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 14139845337
noncomputable def c1310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c3e03fbc0c00c000c30300f1
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  decide +kernel
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 14139853357
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff13037fcc03c4cf1cfc3c0c00c3030c3c3ccc
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe3ffbffe03f8cfe0fc8c3ef0fbcfe
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 14139909357
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034f0df333fcc03c7ff0f033f3000c3c30f3c3f0c
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03f8c3f3cfcc3e0cf83f23f340f200f8f3e
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 14139973357
noncomputable def c1313tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0cfc300cc03c3cf000c3c30fcc3ff0
noncomputable def c1313tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0fc4c3df0f43310f30fccff300f1
noncomputable def c1313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1313tll c1313tlr
noncomputable def c1313trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf83f23fc8c3e3ff7ffdfcf4cfdf3f4cf2
noncomputable def c1313trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc3f33f83fe3ffbf3f
noncomputable def c1313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1313trl c1313trr
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1313t⟩
theorem c1313tll_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tll.values = true := by
  decide +kernel
theorem c1313tlr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tlr.values = true := by
  decide +kernel
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1313tll c1313tlr (by decide +kernel) c1313tll_closed c1313tlr_closed
theorem c1313trl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313trl.values = true := by
  decide +kernel
theorem c1313trr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313trr.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1313trl c1313trr (by decide +kernel) c1313trl_closed c1313trr_closed
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 14139845377
noncomputable def c1314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30f80fe03c4030f0303f2
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1314t⟩
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  decide +kernel
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 14139909397
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13337f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff0cf8f3e03c83f230f80fe
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 14139909437
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf23f37fcd3337ffc03c7ccdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30fcffefff8f3ff3f80fe33f8f3e30f833efcf83fe
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 14139997437
noncomputable def c1317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff03f83f230f8cff33f7cfc03c7c3c00c3c3033f3cfd
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1317t⟩
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  decide +kernel
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 14267845457
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4c32f0cbc3100c3c3cc0c40f1
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fc0fe3fcbff230fb0fe
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 14331845457
noncomputable def c1319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0cbc320fc80f100c3c3cf0c70f1
noncomputable def c1319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ff0feffc8c3e03f8c03
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1319t⟩
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tl.values = true := by
  decide +kernel
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319tr.values = true := by
  decide +kernel
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 1) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 14395845457
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f0c83f2cfc80f100c3c3cf0c70f1
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fc00330f80fec3fb003
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 14523845457
noncomputable def c1321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0333fc3f230f80fef0c40f100c0c3cf0f3c32
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1321t⟩
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  decide +kernel
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 14907845457
noncomputable def c1322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03fbc3303c7c3200c3c3cf0c43f2
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1322t⟩
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  decide +kernel
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 14971845457
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03fbc3303c7c3200c3c3cf0c43f2
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 15035845457
noncomputable def c1324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03fbc3303c7c3200c3c3cf0c43f2
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1324t⟩
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  decide +kernel
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 15355845457
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3e03fbc3303c7c3200c3c3cf0c43f2
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 14203845477
noncomputable def c1326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cf1f3c7c32f3f3ffc00c3030f0f00f1
noncomputable def c1326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffef00ccfff3f83fef0f80fe33f8ffe
noncomputable def c1326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1326tl c1326tr
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1326t⟩
theorem c1326tl_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tl.values = true := by
  decide +kernel
theorem c1326tr_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326tr.values = true := by
  decide +kernel
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1326tl c1326tr (by decide +kernel) c1326tl_closed c1326tr_closed
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 14267845477
noncomputable def c1327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c32f0c80f100c3c3cc0c70f1
noncomputable def c1327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fc0fe3fcbff230fb0fe
noncomputable def c1327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1327tl c1327tr
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1327t⟩
theorem c1327tl_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tl.values = true := by
  decide +kernel
theorem c1327tr_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327tr.values = true := by
  decide +kernel
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1327tl c1327tr (by decide +kernel) c1327tl_closed c1327tr_closed
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 14331845477
noncomputable def c1328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbc320fcb0f100c3c3c03c7032
noncomputable def c1328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333ff0feffc8c3e03f8c03
noncomputable def c1328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1328tl c1328tr
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1328t⟩
theorem c1328tl_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tl.values = true := by
  decide +kernel
theorem c1328tr_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328tr.values = true := by
  decide +kernel
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1328tl c1328tr (by decide +kernel) c1328tl_closed c1328tr_closed
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 14395845477
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcb0f100c3c3c03c7c32
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fc00330f80fec3fb003
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 14523845477
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03fbc0303c7c3200c0c3cf0f03f2
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 14651845477
noncomputable def c1331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c83f230fbffc00c3c3cf3f00f1
noncomputable def c1331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc0333fcffe33fbcfe0ffbffe
noncomputable def c1331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1331tl c1331tr
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1331t⟩
theorem c1331tl_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tl.values = true := by
  decide +kernel
theorem c1331tr_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331tr.values = true := by
  decide +kernel
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1331tl c1331tr (by decide +kernel) c1331tl_closed c1331tr_closed
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 14907845477
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03fbc3303c7c3200c3c3cf0c43f2
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 14971845477
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f80fef0cfc3200c3c3c03c43f2
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 15035845477
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f80fef0cfc3200c3c3c03c43f2
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 15163845477
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c7c320fcbcfc00c3c3c33f3ffc
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc3333fc3fe03f8cfef3f8ffe
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 15291845477
noncomputable def c1336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c83f230fbffc00c3c3cf3f00f1
noncomputable def c1336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffc3333fcffe33fbcfe0ffbffe
noncomputable def c1336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1336tl c1336tr
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1336t⟩
theorem c1336tl_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tl.values = true := by
  decide +kernel
theorem c1336tr_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336tr.values = true := by
  decide +kernel
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1336tl c1336tr (by decide +kernel) c1336tl_closed c1336tr_closed
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 15355845477
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0fef0cccfff0c83f200c3c3c03c4c3e
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 14267845497
noncomputable def c1338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0333fc0feffc8c3ec3fb3f230c83f203c4030f0f3031c3c4ff2
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1338t⟩
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  decide +kernel
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 14331845497
noncomputable def c1339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0333ff0fe30f80fe300cff20fcb3f2c3c4030f0f00f1c0cbff2
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1339t⟩
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  decide +kernel
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 14395845497
noncomputable def c1340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc0333fc00303fb0fec00fff2cfc8ff2c3c4030f0f00f10fc8c3e
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1340t⟩
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  decide +kernel
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 14523845497
noncomputable def c1341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f80fef00c0f100c0c3cf0f03f2
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1341t⟩
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  decide +kernel
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 14907845497
noncomputable def c1342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fcc3e03fbc3303c7c3200c3c3cf0c43f2
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1342t⟩
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  decide +kernel
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 14971845497
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f80fef0cfc3200c3c3c03c43f2
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 15035845497
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0fef0cc3f200c3c3c03c4c3e
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 15291845497
noncomputable def c1345tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16f38201eadcb6792b3ab72d9e40000000ca0407a812d9e400000000602b3a8000ba401ea00026b2b3a812d9e4
noncomputable def c1345tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1eb96e5b3807aa5b96ceacea96e5b3800065b989e000a0001638000000b796000096e627807a80096ce
noncomputable def c1345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57873282) c1345tll c1345tlr
noncomputable def c1345trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x275b80004839d66dcb735ab3a80096de3d66000120c003b72dcd6000e04b7358f59812dcd69d6604b7358f59b72dcd6
noncomputable def c1345trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf96e6b1c003800babf000e96e6b1cf59e5b9ab79d660026adcf59a5b9ab79d6696e6ade759e5b9ab7
noncomputable def c1345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054817163959) c1345trl c1345trr
noncomputable def c1345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970747639502) c1345tl c1345tr
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x196e52dcb72d025a002c0048000), (unpackWindows 6 3 5 0x2b3a80f59d667acc0038000), c1345t⟩
theorem c1345tll_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tll.values = true := by
  decide +kernel
theorem c1345tlr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tlr.values = true := by
  decide +kernel
theorem c1345tl_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57873282) c1345tll c1345tlr (by decide +kernel) c1345tll_closed c1345tlr_closed
theorem c1345trl_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345trl.values = true := by
  decide +kernel
theorem c1345trr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345trr.values = true := by
  decide +kernel
theorem c1345tr_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054817163959) c1345trl c1345trr (by decide +kernel) c1345trl_closed c1345trr_closed
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 2) c1345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970747639502) c1345tl c1345tr (by decide +kernel) c1345tl_closed c1345tr_closed
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 15355845497
noncomputable def c1346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03fbc3333fc3f200c3c3c03c4c3e
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1346t⟩
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  decide +kernel
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 14139845537
noncomputable def c1347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c1347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcffe33fccfe0fc8c3e03f83fe
noncomputable def c1347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1347tl c1347tr
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1347t⟩
theorem c1347tl_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tl.values = true := by
  decide +kernel
theorem c1347tr_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347tr.values = true := by
  decide +kernel
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1347tl c1347tr (by decide +kernel) c1347tl_closed c1347tr_closed
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 14139909557
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13337f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc3f3cfccff0cf8f3e03c83f230f80fe
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 14139845577
noncomputable def c1349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3fe03f8cfe3ff80f10fcbcfc00c3c3cfff0c3e
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1349t⟩
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  decide +kernel
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 14139845597
noncomputable def c1350t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30f80fe03c4030f0f03f2
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1350t⟩
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  decide +kernel
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 15419853237
noncomputable def c1351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcbccdff37cf1c3c4cf1f0373ccc3303ccc030030c0c000c03300f1
noncomputable def c1351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffffecff8ffe33ffcfec3f8cfef0f8ff2ffc8c3e03f83fe
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1351t⟩
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tl.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351tr.values = true := by
  decide +kernel
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 15419853257
noncomputable def c1352tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7c8000b258e6c00268d00000003281cda80002c9579b000018000000000602d4b00001803e6c0000600f9b0009a34
noncomputable def c1352tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d47800048e000004b4e080003773382000a000123807c812db6dcda8000df6407c80037d9b2f2000df6731c812db6d
noncomputable def c1352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3074257062693) c1352tll c1352tlr
noncomputable def c1352trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf9b012d5d2cda80025af807c80096beb2f20025af8f9b25bb9ae5e5e00012380000009696000096ee67a39b25bb9ae
noncomputable def c1352trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2398a5bbccfcd9600272dc003a5bbccf3e6296ef33f365812dde601f2ddce36b31cb7738da000e04b77980038009cb7
noncomputable def c1352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446790415826) c1352trl c1352trr
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071460123790) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4b7604b40048000), (unpackWindows 11 3 5 0x198e6cbc80f98e6c7cdb36a47313e639b2c0038000), c1352t⟩
theorem c1352tll_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tll.values = true := by
  decide +kernel
theorem c1352tlr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tlr.values = true := by
  decide +kernel
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3074257062693) c1352tll c1352tlr (by decide +kernel) c1352tll_closed c1352tlr_closed
theorem c1352trl_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352trl.values = true := by
  decide +kernel
theorem c1352trr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352trr.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446790415826) c1352trl c1352trr (by decide +kernel) c1352trl_closed c1352trr_closed
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 2) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071460123790) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 15419853337
noncomputable def c1353tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03cc3f30c3c3c3000c303030c3330
noncomputable def c1353tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c70ccc03030ccc333cc
noncomputable def c1353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c1353tll c1353tlr
noncomputable def c1353trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3eff343f230f8ccdf037f0d0337ccd
noncomputable def c1353trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ffbffe33ffcfefcf80fe33f83fe
noncomputable def c1353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1353trl c1353trr
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1353t⟩
theorem c1353tll_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tll.values = true := by
  decide +kernel
theorem c1353tlr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tlr.values = true := by
  decide +kernel
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c1353tll c1353tlr (by decide +kernel) c1353tll_closed c1353tlr_closed
theorem c1353trl_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353trl.values = true := by
  decide +kernel
theorem c1353trr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353trr.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1353trl c1353trr (by decide +kernel) c1353trl_closed c1353trr_closed
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 1) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 15419853437
noncomputable def c1354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f0c3cf0f30fcf0c003c00c303030c303c
noncomputable def c1354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc337cf1f0340cd03c70f1cff0ffcfff0cf1
noncomputable def c1354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1354tll c1354tlr
noncomputable def c1354trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8c3ef0f80fecfc8ff2f337fcd0fcbff2
noncomputable def c1354trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcffef3f83fecffbffe
noncomputable def c1354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1354trl c1354trr
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1354t⟩
theorem c1354tll_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tll.values = true := by
  decide +kernel
theorem c1354tlr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tlr.values = true := by
  decide +kernel
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1354tll c1354tlr (by decide +kernel) c1354tll_closed c1354tlr_closed
theorem c1354trl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354trl.values = true := by
  decide +kernel
theorem c1354trr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354trr.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1354trl c1354trr (by decide +kernel) c1354trl_closed c1354trr_closed
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 15419853477
noncomputable def c1355tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3eedd9f6b30fbb25bdacc8eec96f6b30fbb0009ab400000000600fbb00001808eec00006023bb0009ab4
noncomputable def c1355tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdc773eced9771d812db65dc76deced9771d80037d90000000ca0407d8000b2501f6000df6771d8000b65
noncomputable def c1355tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2455503362764) c1355tlll c1355tllr
noncomputable def c1355tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdc7696f671b71d80096be01f696f671b76a8000ca6000096f6678000767d99e01f60025afa3b7800048e000a0001238fb7800048e0000decce0807db7b3b7501f73ecedd4000012d38200013ecce080000009696
noncomputable def c1355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33689885557) c1355tll c1355tlr
noncomputable def c1355trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f60cae368fbb76795d68eedd9e5758fbb25b95d6dc77d9f6718fbb00195d68eec006575a3bb25b95d6
noncomputable def c1355trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xedecfbb8fb8812deee8ee204b7bbb71dcf2b8da01f6dcae36b71db72b8da01f73cae368003812deee
noncomputable def c1355trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3787493390554) c1355trll c1355trlr
noncomputable def c1355trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfd9f773c0038009db7000e96f773cfb8f679daf3ee296e76be3b8a5b9daf8ee3d9e76bcfb88019dafddaadecf3db76acfb3cf68ee33ecfbba3b8b7b3eee000f3ecfbb8fb8cfb3eeeddaa04b73da3b88019daf
noncomputable def c1355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1080376901358) c1355trl c1355trr
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33812896198) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b3ea5bdecf296e400ccfb36f6604b40048000), (unpackWindows 8 3 5 0xdc7603ee3bb1f768ee27dc40038000), c1355t⟩
theorem c1355tlll_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tlll.values = true := by
  decide +kernel
theorem c1355tllr_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tllr.values = true := by
  decide +kernel
theorem c1355tll_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2455503362764) c1355tlll c1355tllr (by decide +kernel) c1355tlll_closed c1355tllr_closed
theorem c1355tlr_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tlr.values = true := by
  decide +kernel
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33689885557) c1355tll c1355tlr (by decide +kernel) c1355tll_closed c1355tlr_closed
theorem c1355trll_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355trll.values = true := by
  decide +kernel
theorem c1355trlr_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355trlr.values = true := by
  decide +kernel
theorem c1355trl_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3787493390554) c1355trll c1355trlr (by decide +kernel) c1355trll_closed c1355trlr_closed
theorem c1355trr_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355trr.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1080376901358) c1355trl c1355trr (by decide +kernel) c1355trl_closed c1355trr_closed
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 2) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33812896198) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 15419853537
noncomputable def c1356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc4cf1f3c73fcc3f03fc03c703c3fc3ff0f3c0030c0c0cf00fc00fc
noncomputable def c1356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffffff8cff0ff8cfef3f8ffef0f83f230f8fcdf3343cdff340fe
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1356t⟩
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tl.values = true := by
  decide +kernel
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356tr.values = true := by
  decide +kernel
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 15419853557
noncomputable def c1357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf037ccdf3c4ff1ffc73fc03c703c00c3030c3f0cf1
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe3ffbffe03f8cfe0fc8c3ef0fbcfe
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1357t⟩
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 15419853577
noncomputable def c1358tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8aedb9eeb322bb25bbacc3e6c96eeb322bb0009ab4000000006022bb00001803e6c0000600f9b0009ab4
noncomputable def c1358tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5c5604b6db731580037d901f2000df6407c8000b250000000ca057158000b25cc560002c9571580037d9
noncomputable def c1358tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072515496652) c1358tlll c1358tllr
noncomputable def c1358tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4b4e0b315cf73b6d01f33dcedb407cb773b6d01f204b6db5715b773b6dcc56ddcedb5715cf73b6d
noncomputable def c1358tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ae204b76b800025bb99e0001b9ee678f97800048e00013dcce08002800048e8ade00012380000009696
noncomputable def c1358tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58143618) c1358tlrl c1358tlrr
noncomputable def c1358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3510465911661) c1358tll c1358tlr
noncomputable def c1358trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5c5696ee71b31580096be01f20025af8f98cf73dae8ae2ddcf6b8f98b773dae8ae33dcf6b971580096be
noncomputable def c1358trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5c56ddd636b31581358da01f204d636807cee7b9c601f296ee719715ee7b9c6cc57b9ee71971581358da
noncomputable def c1358trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3510504241606) c1358trll c1358trlr
noncomputable def c1358trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3e63b9ed75cf98a5bb5d78ae3b9ed75cf9880095d7000fb9ef33e2b880095d78ae296ed75c0038009cb7000eddcf798003cf73de601f33dd636807cb7758da5c573dd636b315cf758da000e04b7798003a5bbccf
noncomputable def c1358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3510522829018) c1358trl c1358trr
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071729794478) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1b9ed2ddcf736ee604b40048000), (unpackWindows 7 3 5 0x3e4f98c571cc56b8ac0038000), c1358t⟩
theorem c1358tlll_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tlll.values = true := by
  decide +kernel
theorem c1358tllr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tllr.values = true := by
  decide +kernel
theorem c1358tll_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072515496652) c1358tlll c1358tllr (by decide +kernel) c1358tlll_closed c1358tllr_closed
theorem c1358tlrl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tlrl.values = true := by
  decide +kernel
theorem c1358tlrr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tlrr.values = true := by
  decide +kernel
theorem c1358tlr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58143618) c1358tlrl c1358tlrr (by decide +kernel) c1358tlrl_closed c1358tlrr_closed
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3510465911661) c1358tll c1358tlr (by decide +kernel) c1358tll_closed c1358tlr_closed
theorem c1358trll_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trll.values = true := by
  decide +kernel
theorem c1358trlr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trlr.values = true := by
  decide +kernel
theorem c1358trl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3510504241606) c1358trll c1358trlr (by decide +kernel) c1358trll_closed c1358trlr_closed
theorem c1358trr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358trr.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3510522829018) c1358trl c1358trr (by decide +kernel) c1358trl_closed c1358trr_closed
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071729794478) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 15483861217
noncomputable def c1359tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdc3c4cf1f3c703100c303000c40f1
noncomputable def c1359tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cb3cdff37ccdf0340cdc3343cd
noncomputable def c1359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1359tll c1359tlr
noncomputable def c1359trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe03fb0fe33f8c3ecfc8ff2ffcbc3e
noncomputable def c1359trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc03cff8ffefff8cff
noncomputable def c1359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1359trl c1359trr
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1359t⟩
theorem c1359tll_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tll.values = true := by
  decide +kernel
theorem c1359tlr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tlr.values = true := by
  decide +kernel
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1359tll c1359tlr (by decide +kernel) c1359tll_closed c1359tlr_closed
theorem c1359trl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359trl.values = true := by
  decide +kernel
theorem c1359trr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359trr.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1359trl c1359trr (by decide +kernel) c1359trl_closed c1359trr_closed
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 16123861217
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33700df034ccdc0c40f100c3c3000c70f1
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff0fef0cccffffc8c3e0fcb3f23fc80fe
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 15483869217
noncomputable def c1361tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd33c7cf1f0340f100c3030f0c70f1
noncomputable def c1361tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbcf2c0cbc3233c83f2
noncomputable def c1361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1361tll c1361tlr
noncomputable def c1361trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffbcfe0ffb0fe30fbc3e03f8cfe
noncomputable def c1361trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3ffff8c03f00ccff
noncomputable def c1361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1361trl c1361trr
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1361t⟩
theorem c1361tll_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tll.values = true := by
  decide +kernel
theorem c1361tlr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tlr.values = true := by
  decide +kernel
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1361tll c1361tlr (by decide +kernel) c1361tll_closed c1361tlr_closed
theorem c1361trl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361trl.values = true := by
  decide +kernel
theorem c1361trr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361trr.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1361trl c1361trr (by decide +kernel) c1361trl_closed c1361trr_closed
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 16123869217
noncomputable def c1362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f337032f0cb0f1f037c3100c3c3003c4ccd
noncomputable def c1362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30cfc33f0fcc3e03fbff2cfc8ff2c0fb0fe
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1362t⟩
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  decide +kernel
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 15483877217
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc3f8c3e03fb0033fc83f2cfcb0f100c00f1f037ff2
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 16123877217
noncomputable def c1364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337c3203370cd33340f1c3c7c3000c0c3030c7c0d
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0cc03fc0fc0fec3fbff2cfc8ff230fb033
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1364t⟩
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tl.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 16443877217
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdff37c0d0f373cd03c70f100c0cf0f3c0c0d
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff03303ff0ff30f80fecfc8ff2ffcb0fe
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 15419893237
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0df3340f133c4ff1cfc0c0c00c3030c3c0f0c
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fe3ffbffe03f8cfe0fc8c3ef0fbcfe
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 15419893337
noncomputable def c1367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c3e03f80f100c000c3033c0d
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1367t⟩
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  decide +kernel
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 15419893357
noncomputable def c1368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c3e03f800d00c0c0c03c7c0d
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  decide +kernel
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 15419893437
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf00f1ffc0c3c0cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff30f8f3e03f8fcdff37ccdfc34ccd0f343f2
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 15419893537
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3343f1f037f0d3cf00fc00c03f030f00f1
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0ff8ffe33fc0fe0fc8c3e3cf8cfe
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 15419893557
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cff0fc8c3e3cfbc0dfc34c3c00c033003c40cd
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 15419893577
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e03fbc0d00c0c3c03c43f2
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part181
