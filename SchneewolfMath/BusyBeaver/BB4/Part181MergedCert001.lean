import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part181
noncomputable def c1373M : Machine 4 := unpackMachine4 15483901217
noncomputable def c1373tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3c4f3f1003c7cff0000c4f0f1f33c3cf30f03c3cc30000c3c030f0cc3c3f0
noncomputable def c1373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf34ffcd3c3343f0d3fc34fccd0cc343c0d3f034f00d00034300d03034f30d
noncomputable def c1373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c1373tll c1373tlr
noncomputable def c1373trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fbfcfe3c3fbff3e003fbf0feff0fbf03e0f0f80ff20f0c803f20c0fbf33e
noncomputable def c1373trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff0c3fcf3033fc0c3cff3c00cfffeffff80ffe3cffbf3fe0fff8fc03
noncomputable def c1373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1373trl c1373trr
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1373t⟩
theorem c1373tll_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tll.values = true := by
  decide +kernel
theorem c1373tlr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tlr.values = true := by
  decide +kernel
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c1373tll c1373tlr (by decide +kernel) c1373tll_closed c1373tlr_closed
theorem c1373trl_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373trl.values = true := by
  decide +kernel
theorem c1373trr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373trr.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1373trl c1373trr (by decide +kernel) c1373trl_closed c1373trr_closed
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 2) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 16123901217
noncomputable def c1374tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c1374tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc343c0d3f034f00d003c4000d0c0340c0d
noncomputable def c1374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1374tll c1374tlr
noncomputable def c1374trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f23ff3430320f0c8fccd0fc34ff0d3c334f3cd
noncomputable def c1374trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fcff330c3fcfc330f0f800fe3c0ccf333
noncomputable def c1374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1374trl c1374trr
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1374t⟩
theorem c1374tll_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tll.values = true := by
  decide +kernel
theorem c1374tlr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tlr.values = true := by
  decide +kernel
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1374tll c1374tlr (by decide +kernel) c1374tll_closed c1374tlr_closed
theorem c1374trl_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374trl.values = true := by
  decide +kernel
theorem c1374trr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374trr.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1374trl c1374trr (by decide +kernel) c1374trl_closed c1374trr_closed
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 15419909217
noncomputable def c1375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30f80fef03403003c43f2
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  decide +kernel
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 15483917217
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f230fbfcdf037ccdf0c8cf1f3c7c3100c303003c7ff1
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcf3f30ffc3ffcfcffefffbcfe03f8cfe0ffbc03
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 16123917217
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef0c83f2f337c0d3337fcd3fc4cf1f3c7c3100c3c3003c7ff1
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cffc3f0cfff3ff0ccffefffbcfe03f8cfe0ff8c3f
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 15419933237
noncomputable def c1378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf0300ccc33000c00c3030f0c300c
noncomputable def c1378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3c7c3d33f70f1cf33fcc03c4cf1
noncomputable def c1378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1378tll c1378tlr
noncomputable def c1378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0f80fec3fbff20fcb3f23fc8c3e
noncomputable def c1378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffffe0ffb3fe3ff8cff
noncomputable def c1378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1378trl c1378trr
noncomputable def c1378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1378tl c1378tr
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1378t⟩
theorem c1378tll_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tll.values = true := by
  decide +kernel
theorem c1378tlr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tlr.values = true := by
  decide +kernel
theorem c1378tl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1378tll c1378tlr (by decide +kernel) c1378tll_closed c1378tlr_closed
theorem c1378trl_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378trl.values = true := by
  decide +kernel
theorem c1378trr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378trr.values = true := by
  decide +kernel
theorem c1378tr_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1378trl c1378trr (by decide +kernel) c1378trl_closed c1378trr_closed
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1378tl c1378tr (by decide +kernel) c1378tl_closed c1378tr_closed
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 15419933337
noncomputable def c1379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe33fc3f233f7cfd30fbc0c03c400c00c3c303033c3d
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1379t⟩
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  decide +kernel
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 15419933357
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfff3f43f230f8c3df0f7c0c00c3c3003c4cfd
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 15419933377
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdf0f7fcc03c7f3dfc33ff0f033f3000c3c30f3c3ccc
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ffbcfe0ffbffe03f8f3efcf8c3efff43f2f0f8cfe
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 15419933437
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33ffcfd0fc8c3e03c7c3d00c3c30f0f0cfd
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 15419933537
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffccfe0ff8ffe0fc8c3e33f7cfdfff40fe
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 15419933557
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33ffcfd0fc8c3e03c7c3d00c3c30f0f0cfd
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 15419933577
noncomputable def c1385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7c3d33f7cfdf3f3ffc00c3c30f0f00f1
noncomputable def c1385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ffbffe33ffcfe30f80fe33f83fe
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1385t⟩
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  decide +kernel
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 15419933597
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0fc8c3e03fbc3d33f7c3c00c3c3003c7cfd
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 15483941217
noncomputable def c1387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fcbc3df3f7ffd03c4cf100c3030f0c7cf1
noncomputable def c1387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffef00ccfff3f83fef0f80fe33f8ffe
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1387t⟩
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  decide +kernel
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 16123941217
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3333fcc3ef0c83f203fbc3d33f7c3100c3c3003c7cfd
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 15483949217
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbcfdfff7c3233c7cf100c303003c7c3d
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffef00ccfff3f83fef0f80fe33f8ffe
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 16123949217
noncomputable def c1390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbffdf0c83f2f0f4cfd00c3c3003c7cfd
noncomputable def c1390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc3333fc3fe03f8cfef3f8ffe
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1390t⟩
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tl.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tr.values = true := by
  decide +kernel
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 15483957217
noncomputable def c1391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8c3ef3f7ffdf0c8cf1f3c7c3100c303003c7c3d
noncomputable def c1391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefffbcfe03f8cfe0ffbc03
noncomputable def c1391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1391tl c1391tr
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1391t⟩
theorem c1391tl_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tl.values = true := by
  decide +kernel
theorem c1391tr_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391tr.values = true := by
  decide +kernel
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1391tl c1391tr (by decide +kernel) c1391tl_closed c1391tr_closed
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 16123957217
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff03f83f230fbc33f3f7c3d33f7c3100c3c3003c7c32
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 15419973237
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff0fe33fcc3e3fcbff203f83f2c3c7c3df330030c030ccc03c73f2
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 15419973257
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3dc3f40f10fc703d3fc0ccc00c0cf00fc0fcc
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffccfe0ff8ffe0fc8c3e0ff73fdfff40fe
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 15419973337
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33fc3f230f8f3e03c7c3d00c030c3333f3d
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 15419973357
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d0cf7f3d3f300f100c00f033303f1
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0ff8ffe33fc0fe0fc8c3e3cf8cfe
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 15419973377
noncomputable def c1397tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc4f0f13cfc43fcc000c030cc0cf3000f1
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f80ff20c0f80cf23c3f4f3fd3fff403f2
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c1397tll c1397tlr
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc30ff0cffc333f3fffbfffe0fcfc0ffe3cffbf3fefc3f80f3e003f8f0fe0cff83ffe
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1397t⟩
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tll.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tlr.values = true := by
  decide +kernel
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 15419973397
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3df3f7ffd03c4cf100c0ccc3f30ff1
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe0cfccfff3f83fef0f80fe33f8ffe
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 15419973437
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcc3e03fbcfdf0f4cfd0fcbffc0ff0ffc33f0030f0c3c3cf3f00f1
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 15419973457
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e03fbc3d00c0cfc03c43f2
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 15419973477
noncomputable def c1401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef3f7ffd0fc80f100c0cfc3ff3c3d
noncomputable def c1401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33fc3fe03f8cfef3f8ffe
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  decide +kernel
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 15419973537
noncomputable def c1402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c43f1f0f43fc00c03f033f0ffc
noncomputable def c1402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcffe33fccfe0fc8c3e03f83fe
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tl.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402tr.values = true := by
  decide +kernel
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 15419973557
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc7c3df3f4ffc00c03f033f00f1
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcffe33fccfe0fc8c3e03f83fe
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 15419973577
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc0fe0fc8c3e0ffbc3df3f4ffc00c0cfc03c7ffd
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 15419981217
noncomputable def c1405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff7c3d00c00f10fc4cfd
noncomputable def c1405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcffe33fccfe0fc8c3e03f83fe
noncomputable def c1405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1405tl c1405tr
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405tl_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tl.values = true := by
  decide +kernel
theorem c1405tr_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405tr.values = true := by
  decide +kernel
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1405tl c1405tr (by decide +kernel) c1405tl_closed c1405tr_closed
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 15419989217
noncomputable def c1406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3fe03f8cfe3ffbffd0fcbc3d00c00f1f3f4c3e
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1406t⟩
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  decide +kernel
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 15419997217
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcff30f80fef0f403003c43f2
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 16699845217
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffef3f83fefffbc3e03f83f200c00f130f8cfe
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 18043845217
noncomputable def c1409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8c3ef0f80fe33c7cf100c303003c43f2
noncomputable def c1409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc030ff8ffefffbc3f
noncomputable def c1409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1409tl c1409tr
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1409t⟩
theorem c1409tl_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tl.values = true := by
  decide +kernel
theorem c1409tr_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409tr.values = true := by
  decide +kernel
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1409tl c1409tr (by decide +kernel) c1409tl_closed c1409tr_closed
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 18107845217
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ff0fe30f80fef00cff20fcb3f2c3c4030c0c40f130cbff2
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 18363845337
noncomputable def c1411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fcc3e03fbc03f0300f100c000c30303f2
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1411t⟩
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  decide +kernel
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 18363845397
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ffc3ff00c003300c03f30f80f10fc8c0c00c000cf0300fe
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 18363845537
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff00fc33f0c3c00c03f0f0f3cfc
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0ff8ffe30f80fe33fbc03
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 18363845597
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ff00cc3f03fc3f230fbc3c00c0c3c03c40fe
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 1) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 18683861217
noncomputable def c1415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ccdf334c3203c70f100c3c3000c700d
noncomputable def c1415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33fc0fe3fcbff230fb0fe
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1415t⟩
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tl.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415tr.values = true := by
  decide +kernel
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 1) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 18683869217
noncomputable def c1416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff03fb03e30fbc33f3cbccd33c80f100c3c3033343f2
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1416t⟩
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 1) c1416t.values = true := by
  decide +kernel
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 18683877217
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3343f2cfcb0f100c3c3003c4ccd
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc0ffc3f33fcc3330f80fec3fbc33
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 18683901217
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x59c631d55000b18ead34002ea3ab4d0001ae72c74000739628100011d59854f9c8003d250000000ca04b3a8f518e82cea01ea3c0b3ac6318e80000000060339480001802ceba8c63a00006acc281
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x167a8eab6c0598f5caf3000e002f2fcf9c800048301f200032bc059c63aadb000b1d5a6c8002800058e0000002de580038f5ce6501663d4755407c807ae65000005bce08002eb9c9da
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24136326485) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xd7383d7351d463a00f51d587a8ea318c62002c0018000), (unpackWindows 6 3 5 0xf9c80f90166001c0028000), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24136326485) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 18683941217
noncomputable def c1419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff03f83f230fbc33f3f7c3d33f7c3100c3c3003c7c32
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1419t⟩
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  decide +kernel
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 18683949217
noncomputable def c1420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8c3ef0f80fe33f7cfd00c3c3003c43f2
noncomputable def c1420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc330ff8ffefffbc3f
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1420t⟩
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  decide +kernel
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 18683957217
noncomputable def c1421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3f33fcc3e03fbc3333f7cfd00c3c3003c43f2
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1421t⟩
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 1) c1421t.values = true := by
  decide +kernel
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 18683981217
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83fd3ff7ffd0fc4cfd00c3c3003c7cfd
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3ffbc3303f8cfe0ffbc3f
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 18683989217
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f83f230f8cfd00c3c3003c7cfd
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f3ffbffef0cccff
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 18683997217
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff30fbcfd0fc80f100c3c3033f40fe
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 18747845217
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0fef0cfc3ff0c83f200c3c3103c4c3e
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 19003845337
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc8fcc3333cccff3030c3c30c0c00c000cf033f0c
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffcf3ffcfc333cf80fefccfc3f
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 19003845397
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fe03f8cfe30f83f10fc8f3eff303cc3f30ccc00c00f0f3300f1
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccffffcfcf33fcff33f0cc33333cfc3f
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 19003845537
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3ffbc3303f8cfe0ffbc3f
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 19003845597
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff03f83f230fbcfc00c0cfc03c7c33
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 20539877257
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20fc40cd0f343cc00c00f00fc00f1
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcffe03f8cfe0ff803f
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 20539949257
noncomputable def c1431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e03f80fd00c03cc03c43f2
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1431t⟩
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  decide +kernel
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 20539853357
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d33c833103c43f133303cc00c00f00fc0fcc
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff33f83fe3fc8c3e03f8ffe
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 20539861357
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83f10c34cf23f3033100c0ccc0f300f1
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0ff8ffe30f80fe33fbc3f
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 20539869357
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10c340f20f30fcc00c00cc3330331
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f3fc8c3e03fbc3f
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 20539893357
noncomputable def c1435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c430d33c8fcc00c0ccc0f30331
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc3f30f8f3e03fbf3f
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1435t⟩
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 20539933357
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff433103c433d33303cc00c0cf03fc0fcc
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffc0fe0fc8ff230fbc3f
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 20539941357
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff23fc433d33c833103c43cc00c0ccc3f30cf1
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fc3fe3ff8cfef0f80fef3fbffe
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 20539949357
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f10cf4fcc00c0ccc0f30331
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f3fc8c3e03f8cff
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 20539973357
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff20fc433d33c8fcc0cc4ccc00c00f00f300f1
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff0ff8ffe3cf80fe33fbc3f
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 20539981357
noncomputable def c1440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c433d33c8fcc00c0ccc0f30331
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc3f30f8f3e03fbf3f
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1440t⟩
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 20539989357
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20fc80f10cf40f20f30fcc00c00cc3330331
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff30ffc3f30f8f3e03f8f3f
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 21243845377
noncomputable def c1442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fc0fe30f8f3e33cc332ff300f1f330030f033f0c0f303f2
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1442t⟩
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  decide +kernel
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 20667845397
noncomputable def c1443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe33f83fe0c0c3f230f80f100c03cc0fc40fe
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1443t⟩
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  decide +kernel
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 20731845397
noncomputable def c1444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03f830330fc0f20fc83cc00c00cc03c4c3e
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1444t⟩
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  decide +kernel
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 21307845397
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f83f230f8cf100c03cc03c4ff1
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc33333fcffe33fbcfe0ffbffe
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 21371845397
noncomputable def c1446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f8f3e33c83f23fc8fcc03c4ccc00c00f00f303f1
noncomputable def c1446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff0ccfc3f33f83fe3ff833f
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1446t⟩
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  decide +kernel
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 21435845397
noncomputable def c1447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe0fc8c3e3cf8fcc03c4ccc00c00f00f303f1
noncomputable def c1447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff3fcfc3f3ff833333cc33f
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1447t⟩
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  decide +kernel
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 20539909437
noncomputable def c1448tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1448tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3340f13334ffc33f3cfc0ff3ffc
noncomputable def c1448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1448tll c1448tlr
noncomputable def c1448trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcf8c3eff340f20fc833e
noncomputable def c1448trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33ffffef3f83fe3ff8c3f
noncomputable def c1448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1448trl c1448trr
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1448t⟩
theorem c1448tll_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tll.values = true := by
  decide +kernel
theorem c1448tlr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tlr.values = true := by
  decide +kernel
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1448tll c1448tlr (by decide +kernel) c1448tll_closed c1448tlr_closed
theorem c1448trl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448trl.values = true := by
  decide +kernel
theorem c1448trr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448trr.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1448trl c1448trr (by decide +kernel) c1448trl_closed c1448trr_closed
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 20539917437
noncomputable def c1449tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c1449tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff3cfcfcf00fc33f03fc
noncomputable def c1449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1449tll c1449tlr
noncomputable def c1449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffff3f33fc33f0ff8ffe3cfc0fe30f8f3eff34ccdf334fcd0fc8cfe
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1449t⟩
theorem c1449tll_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tll.values = true := by
  decide +kernel
theorem c1449tlr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tlr.values = true := by
  decide +kernel
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1449tll c1449tlr (by decide +kernel) c1449tll_closed c1449tlr_closed
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449tr.values = true := by
  decide +kernel
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 20539997437
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffe33fc3ff03f8cfef3f43f230f83fe
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 20539877457
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd0fc83f133343cd3fc03fc00c0cf00fc00f1
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff3ffb03f03f8cfe0ff80ff
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 20539893457
noncomputable def c1452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23fc4ccd3f340f100c033c0ff0cf1
noncomputable def c1452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ffbffe33ffcfef0f80fe33f83fe
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1452t⟩
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  decide +kernel
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 20539949457
noncomputable def c1453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffffe33fc3fe33fbcfe3ffbc3e0fc8c3e33f40300ff00f13ff40fe
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1453t⟩
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  decide +kernel
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 20987845597
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fc80f10fc4cf20ff0ffc00c03f033f0331
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ff83c303f8cfe0ffbc3f
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 21819853257
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0fc8c3e03f800d00c00cc03c43cd
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 21819853297
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f80fe00fc3cd00c00cc03c43f2
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 21819853477
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e03f83cd00c00fc03c43f2
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 21883861217
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320fc800d03343cd03c4cf100c303000c7cf1
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffef00ccfff3f83fef0f80fe33f8ffe
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 22523861217
noncomputable def c1459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf34ccd03370cdf3370f1003403100c3c3003c700d
noncomputable def c1459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff03fb0fef0ccff2ffc83f2ff34c32cfc8c3e
noncomputable def c1459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1459tl c1459tr
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1459t⟩
theorem c1459tl_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tl.values = true := by
  decide +kernel
theorem c1459tr_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459tr.values = true := by
  decide +kernel
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1459tl c1459tr (by decide +kernel) c1459tl_closed c1459tr_closed
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 21819933297
noncomputable def c1460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f83fd0fc8c3e03c4cf100c0ccc3f30ff1
noncomputable def c1460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fff0ff33ff3ff3ffbffe33fbcfe0ffb03f
noncomputable def c1460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1460tl c1460tr
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460tl_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tl.values = true := by
  decide +kernel
theorem c1460tr_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460tr.values = true := by
  decide +kernel
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1460tl c1460tr (by decide +kernel) c1460tl_closed c1460tr_closed
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 21819933477
noncomputable def c1461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffffe33fc3fe33fbcfe3ffbc3e0fc8c3e03c403033f0ffc0ff40fe
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1461t⟩
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  decide +kernel
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 21883941217
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff4cf1f3c7c3100c303003c7c3d
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3ffbffef00ccfef3fbc3e0fc8c3e03f83fe
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 22523941217
noncomputable def c1463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccff30fbc320fc80fef3f7c3d33f7c3100c3c3003c43fd
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1463t⟩
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  decide +kernel
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 24827845217
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3c3f0ffcff30f83f23fc80f100c033133c80fe
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 25083845277
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0fc8ff2c0f80f100c0ccc3f30cf2
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3fc3fb3fe0fcccff
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 25083845477
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8c3ef0f80f100c0cfc3ff03f2
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffef3f83fe3ff83f3
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 25083845497
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff03f83f230f8ffc00c0cfc03c43f3
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 124693257
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83c330f83cd0fc8f3e0c340f100340cc00c03300f300cd
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 124709257
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc303f0c03f20c0f800fe003c400cd000c0030c00f300332
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 1 3 2 0x0), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 2) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 124717257
noncomputable def c1470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c43f100340cc00c00f00fc03cc
noncomputable def c1470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ff80030c0ccfe0fc8c3e03f83fe
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1470t⟩
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tl.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470tr.values = true := by
  decide +kernel
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 124749257
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c303e003f800fd000c003cc003c403f2
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 124773257
noncomputable def c1472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f10fc40cc00c00f00fc03cc
noncomputable def c1472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe3ff80fe0ff43f230f8cfe
noncomputable def c1472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1472tl c1472tr
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1472t⟩
theorem c1472tl_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tl.values = true := by
  decide +kernel
theorem c1472tr_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472tr.values = true := by
  decide +kernel
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1472tl c1472tr (by decide +kernel) c1472tl_closed c1472tr_closed
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 124781257
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30ff8ffe03f83f230f8cfe03f43f100f43cc00c00cc03c43fd
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 124789257
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c303c83f230f803d03f43cc00c00cc03c43fd
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 14204645297
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20cfcb33cc003c4c0f1cc03003cc000c300300c03033cc
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc00ff303fc0fff303f8c0030c0fb303e003f80fc3
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 124693437
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83c330fbfcd0fc8f3e0f34ccdf337ffc0ff0ffc03c4fcd
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 124709437
noncomputable def c1477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff3cfc03f0cfc0ff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cffefffbcfe03f8cfe0ff8f3e30f833e03cbccd3f37fcd0fcbf3e
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1477t⟩
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tl.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477tr.values = true := by
  decide +kernel
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 124749437
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0f0fcfe0ff8ffef0f80fef3f43f230f8cfe
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 124773437
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3e03fbcfdfff00f133f43f2
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 124781437
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff00fc33f0c3c00c3c30f0f3cfc
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c0fe33f83fefff43f2f3f43fd3ff4c3e
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 124789437
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff8ffefff8c3e33f7cfd0fc80fe
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 124693457
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcd00fc830cd0cfc43ff10cf340ffc003c40f3c000c0033c00ff030f1
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff80fc33cff80ffe0fff8f0fe00ff800fe0c0f8f03e0c3f833fe
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 124709457
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf3e03f8c3e0fc803e0cf8fcd3c34ccd03c403003f03fc30340f2
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 124749457
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f83ffd00fc80ff2003c430fd000c003fc03ff033fd
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c0ffe0fff8fffe00ff833fe003f830fe3c3f8f3fe
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 124773457
noncomputable def c1485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0cffd0fc8c3e03c4c3d00c00fc0ff0cfd
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1485t⟩
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 1) c1485t.values = true := by
  decide +kernel
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 124781457
noncomputable def c1486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d03f40f100c00fc0ff03f1
noncomputable def c1486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe3ff80fe3ff43f230f8cfe
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1486t⟩
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tl.values = true := by
  decide +kernel
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486tr.values = true := by
  decide +kernel
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 124789457
noncomputable def c1487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c30fc8c3e03f8c3d33f43fc00c00fc03c4ffd
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1487t⟩
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  decide +kernel
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 124645477
noncomputable def c1488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c0fe33f83fe03c43f200c00fc0ff0c3e
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1488t⟩
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  decide +kernel
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 20604645497
noncomputable def c1489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0fe0f0cc3f03c43f200c00fc0ff0c3e
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1489t⟩
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  decide +kernel
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 188653257
noncomputable def c1490t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc300fc8303e003f8000d000c000cc003c403cd
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1490t⟩
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490t.values = true := by
  decide +kernel
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 188653397
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30c0f800fe00c0c03cd000c000cc003c403f2
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 188653477
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c303e003f803cd000c000fc003c403f2
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 188717217
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f0c3fe03f8cfe3ff83cd0fc83f100c00f10334c3e
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 188733477
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f80ffd00fc80ff20fff000f1000c030fc0cff003fd
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c0ffe0fff8fffe00ff833fe003f830fe3c3f8f3fe
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 188749217
noncomputable def c1495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c0fe33f83fe0ff43f200c00f103f4c3e
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1495t⟩
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  decide +kernel
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 14396645237
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2c3c4cf13f303cccf300f1c330c0c033000c00c3030c030ccc
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff3f0c3c3cf0c0ff0ffb0fe33fbc3e3fc8c3e03fb3fe
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 14396645277
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc303e003f80fc30c3c803f2000c030cc003c4c03e
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 14396645337
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff3cf83f230f80fe3f30f0c3330c0c00c000c0c300f1
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 14396645377
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fcf3e30f833e03f83f203c40f233300303030f0c3f3003e
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 14396645477
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc320fc8c3e33f0ffc00c0c3cf0f00f1
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0ff33ffcff3ffbffe33fbcfe0ff83c3
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 14396645537
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10ff0ffc03c40fc00c03f030f0cfc
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc3fe30f80fe33f8ffe
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 14396645577
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff03f83fe0f0c0f10fc8cfc00c0c3c3ff0c3e
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 14396645597
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcc3e03f83c33ff00f100c0c3c33f03f2
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 1788645497
noncomputable def c1504tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x48e2d13558400048b44755d0e38e2d13558448e38b44d561125560002d9440000000000c01665a000003006996800000c00e55a0002d944
noncomputable def c1504tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xb4459665f00000b0e6997c00002c38000000b447020000111c8140555990000df6955a6400037da4000500000b0e
noncomputable def c1504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1504tll c1504tlr
noncomputable def c1504trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x4477521755664000b45f956990002d17e00000b447200ce3952d13616a01254b44d8569255600b44d663956802d1359923952d13616a
noncomputable def c1504trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x491361395d238e44d84e57012391361395d239500b45a3755664000068bd569900001a2f38e5402d168dce38e44d84e57
noncomputable def c1504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 5038008456735) c1504trl c1504trr
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22230981922) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x2d12d134000b2d11c0000), (unpackWindows 12 3 6 0x39569569955665255601255239538e54001201239238e38e380000), c1504t⟩
theorem c1504tll_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tll.values = true := by
  decide +kernel
theorem c1504tlr_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tlr.values = true := by
  decide +kernel
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1504tll c1504tlr (by decide +kernel) c1504tll_closed c1504tlr_closed
theorem c1504trl_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504trl.values = true := by
  decide +kernel
theorem c1504trr_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504trr.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 5038008456735) c1504trl c1504trr (by decide +kernel) c1504trl_closed c1504trr_closed
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22230981922) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 14588645237
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d6c00036e1056b37c1b66b5acdf06d9000133a0a06b5aae6fb6c0000000ca0400acdf06d9002ab99edb2b5b0173b3cadac002f13015b0173b1c00000000602d8c0000180b5b000030b015aae6fb6c
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5b2e6f85bad6b37eeadc15b2e6f85b002b37eeadc0002e67403000133eea5c15acdfbab7ad5ab9bf70ad6c000b9b6055ab9bf708000000b996000a000163ad86800058e000ab99f68ab6b01737e2
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1520514) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1735cde002d7338000), (unpackWindows 8 3 5 0xb5b15b5ab5b02b6ad6a0ad400a8000), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1520514) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 14588645277
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcff83c303fb03e30fb0fe0fc80f133c8fcc00c0ccc0cc4ff2
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 14588645477
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33c83f23fc833100c0cfc3ff00f1
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe0f0c3fe03f8cfef3f8ffe
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 764645237
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2fcf3000f1c03c433ccccf30c0cc000c3000cf0330f3cc
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fcc00fef0fc8303ec03f8cff3
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 764693257
noncomputable def c1509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc034fcc03c4f3000c0c300cc0ccc
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3e03f83f203370cdcf34c3e
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tl.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 764773257
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3f300f10fc4ff000c0cf00fc0ccc
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f83fe3ff8c3e0ff73fd0fc80fe
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 764781257
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd3fc703dc3f40f100c0ccc3f30cf1
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 8444645277
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc8fcc00c033033300f1
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3fe0fcc0fe30fb33e3cfb0fe
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 9724645277
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcff83f303fb03e30fb0fe0fc80f133c8fcc00c0ccc0cc4ff2
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 21244645277
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20fc4cf20fc8fcc00c03f033300f1
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8ffe0fcccfe30f80fec3f83fe
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 22524645277
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e33c83f23fc80f100c0ccc3f303f1
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe0fcc3fe03fb0fe33fb3fe
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 17404645297
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f80fec3fbff2cfc8ff230f8c3203c70f13f300303333cccff303f2
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ff03f03fc3ff3fcc3f3cfccffe0ffb3fefffbff3
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 22524645297
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3fc43f230f80f100c0ccc3f30cf1
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0fcf03fc3fcffe33fbcfe0ffbffe
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 23804645297
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffc0fc0fe0fcf0ff3fc8cf20fc8fcc00c0ccc03c4c3e
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 764661357
noncomputable def c1519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcccfe30f80fe0ff83f10c34fcc00c0ccc03c43f2
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1519t⟩
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  decide +kernel
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 764741357
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ff10cf40f100c0ccc3f30cf1
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfef0f80fe33f83fe
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 3324645397
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30c3c3fe03f8cfe3ff83f10fc8fcc00c0ccc03c4c3e
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 16124645397
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8ff10fc80f100c0ccc3f30cf1
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffffe0fcc3fe03f8cfef3f8ffe
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 764693437
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fccc3eff343f23cfbccd0f340f13ff3ffc3334fcd
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 764709437
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdfff3cfc3ff00f1fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ff8cfef3f8ffefcf833e3cf83f2ff340f230f80fe
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 764749437
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ffc03c4cfd33f3cfc00c3c30f0f0ffc
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 764773437
noncomputable def c1526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f330f80fef3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1526t⟩
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  decide +kernel
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 764781437
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe0ff8ffe0fc8c3e0ff4ffdfff40fe
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 764789437
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c3c30f0f3cfc
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff80fef3f43f230f83fe
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 764693457
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcd00fc8f0cd3cfc4fff13cf343ffc003c43f3c000c0333c0cff0f0f1
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffe03fcc3ffefcff80ffe3fffbf0fe0cff800fe0c0fbf03e3c3f8f3fe
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 764709457
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fccc3eff343f23cfbc0dfc34ffc00c0cfc03c7ccd
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 764749457
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303efc0f8fffd00fc80ff2003c4f0fd000c033fc0fff0f3fd
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3ffe3fffbfffe3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 764773457
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0fcfffd0fc8c3e03c7c3d00c0cfc3ff3cfd
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 764781457
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40f100c0cfc3ff03f1
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fe3ff80fefff43f230f8cfe
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 764789457
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f333f8c3e03f83fefff7c3df3f4ffc00c0cfc03c43f2
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 764645477
noncomputable def c1535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ff8cfef3f8ffef0f83f230f8ffc00c0cfc03c40fe
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1535t⟩
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  decide +kernel
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 4604645497
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f800fe3ffc80ff20ffcbc03e0cfc8f0f200fc83ffc000c033fc003c4f3f2
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3cffcf3cf3cf0cf0cf3c0fcff3ff80ffe33ff8c3fef03f803fef0ff80ff3
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 2) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 11004645497
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f03f83f3fc3c3f230f8ffc00c0cfc03c4f3e
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 17404645497
noncomputable def c1538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0fc8c3ef0f80f100c0cfc3ff3c32
noncomputable def c1538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fccfff3ffffef3f83fe3ff83f3
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1538t⟩
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  decide +kernel
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 21244645497
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc0fe0fcfc3f03c43f200c0cfc3ff0c3e
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 23804645497
noncomputable def c1540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0fcc3fe3ffbc3f03f83f230f8ffc00c0cfc03c4cfe
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1540t⟩
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  decide +kernel
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 25084645497
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff03f83f230f8ffc00c0cfc03c43f3
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 828653237
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2ccf34f3cdfcf3400f1c03c4c0cc000c3000cf033033cd
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fcc00fef0fc8303ec03f8cff3
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 2) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 828653257
noncomputable def c1543tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcb03f2ccf34f3cdfcf3700f1c0037c0cc000c0c0cc003c433cd
noncomputable def c1543tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fcc00fef0fc8303ec03f8cff3
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1543t⟩
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tl.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543tr.values = true := by
  decide +kernel
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 2) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 828653337
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc0c3330cc33000c00c0c303cc300c
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3e03f83f20334ccd3f34c3e
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 828653397
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff20c0f83fcd3ffc433cd00fc800f13c3c4c3cc000c0c0cc33f30f3f1
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3303fcffffe0fff8fffe0ccccf3fefcffbf0fe003f8f0fe0cff80ffe
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 2) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part181

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part181
noncomputable def c1546M : Machine 4 := unpackMachine4 828653437
noncomputable def c1546tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fcc00f0c03ccc0f0f030000c03030cc0c0003c
noncomputable def c1546tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc337c0cd0c33700cd003c700f100334c0cd
noncomputable def c1546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c1546tll c1546tlr
noncomputable def c1546trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfe30fcbc3f20c0f803f2ccf34f3cdfcf3703f2
noncomputable def c1546trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c1546trl c1546trr
noncomputable def c1546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1546tl c1546tr
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1546t⟩
theorem c1546tll_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tll.values = true := by
  decide +kernel
theorem c1546tlr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tlr.values = true := by
  decide +kernel
theorem c1546tl_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c1546tll c1546tlr (by decide +kernel) c1546tll_closed c1546tlr_closed
theorem c1546trl_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546trl.values = true := by
  decide +kernel
theorem c1546trr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546trr.values = true := by
  decide +kernel
theorem c1546tr_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c1546trl c1546trr (by decide +kernel) c1546trl_closed c1546trr_closed
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 2) c1546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1546tl c1546tr (by decide +kernel) c1546tl_closed c1546tr_closed
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 828653537
noncomputable def c1547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c1547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe0ff8ffe0fc8c3e33343cd3f340fe
noncomputable def c1547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1547tl c1547tr
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1547t⟩
theorem c1547tl_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tl.values = true := by
  decide +kernel
theorem c1547tr_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547tr.values = true := by
  decide +kernel
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1547tl c1547tr (by decide +kernel) c1547tl_closed c1547tr_closed
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 828653557
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33c4ff133373fc00c303cc3f00f1
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 828653597
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdff34ccdf3c7c0df3373fc03c703c00c3030c3f0cf1
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcfcf3fff8cf30fcfcfe0ff80fe30fbc3e33f8ffe
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 8508661217
noncomputable def c1550tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x34600000a01a4880000a01954838e8a885149dcc8af09549dcc8af00025dcc3e40206838e566000000000600000109606000001dce0600514838e8a88
noncomputable def c1550tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x124270b343570d80073a392069dce302d124000b34351240b0b3435000261f28252068000302d0000b030a0100027030a01002458d201d2069096302d
noncomputable def c1550tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 199169) c1550tlll c1550tllr
noncomputable def c1550tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x954a3c9790d78e038e6d1d6328013a4cd00961d150d5514a3c9790d78c49b394b520c61d194b534624a14e59124072b5e690051dcc807d78c61d194b5
noncomputable def c1550tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x4aa26455f49632a6455f49632a4c3a5454aa07455f4963287455f4929024bb7f3134624bb7f39a4f07477125a4f2647712570da4bb7f314aa24c3a545
noncomputable def c1550tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8306966687005) c1550tlrl c1550tlrr
noncomputable def c1550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10258529403981) c1550tll c1550tlr
noncomputable def c1550trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x263c94242206a1d15a620000b0b1a16000270b1a166c74000261e0015096160e0015dce160e44140000e02000058d0e020014000160e000000b1a16
noncomputable def c1550trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x78e09b35ada78e21d15ada632874792be4aa264792be632a64792be20bc38e8eae124074792be309e3c9868634624c3a29e00963c976a24aa074792be
noncomputable def c1550trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7754564724342) c1550trll c1550trlr
noncomputable def c1550trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x94bddcc8f1620c63c9772a50bc38e8f1694bc38e8f1650bddcc8f1670da4c3a2fe29024c3a2fe6cfe3c986ee80fe3c986ee34624c3a2fe00521d16b02
noncomputable def c1550trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xa4f19ad62e3a4f28ad62e300024bb9c9712424bb98c7a4f24bb98c700024a12c2700028b54a530000687120334600071c17a4880071c1712428ad626b
noncomputable def c1550trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8299550963498) c1550trrl c1550trrr
noncomputable def c1550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 3366781028078) c1550trl c1550trr
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 3303903596034) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 2 7 0x21d17739dcc8f266471d1e4c392ec9b39285096004c38e163670b2c2c00b001c000), (unpackWindows 18 2 7 0x95494526328a40a4f1e3870d9e3120c52a800969222068d1800504900024000), c1550t⟩
theorem c1550tlll_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tlll.values = true := by
  decide +kernel
theorem c1550tllr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tllr.values = true := by
  decide +kernel
theorem c1550tll_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 199169) c1550tlll c1550tllr (by decide +kernel) c1550tlll_closed c1550tllr_closed
theorem c1550tlrl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tlrl.values = true := by
  decide +kernel
theorem c1550tlrr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tlrr.values = true := by
  decide +kernel
theorem c1550tlr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8306966687005) c1550tlrl c1550tlrr (by decide +kernel) c1550tlrl_closed c1550tlrr_closed
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10258529403981) c1550tll c1550tlr (by decide +kernel) c1550tll_closed c1550tlr_closed
theorem c1550trll_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trll.values = true := by
  decide +kernel
theorem c1550trlr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trlr.values = true := by
  decide +kernel
theorem c1550trl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7754564724342) c1550trll c1550trlr (by decide +kernel) c1550trll_closed c1550trlr_closed
theorem c1550trrl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trrl.values = true := by
  decide +kernel
theorem c1550trrr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trrr.values = true := by
  decide +kernel
theorem c1550trr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8299550963498) c1550trrl c1550trrr (by decide +kernel) c1550trrl_closed c1550trrr_closed
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 3366781028078) c1550trl c1550trr (by decide +kernel) c1550trl_closed c1550trr_closed
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 3303903596034) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part181

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part181
noncomputable def c1552M : Machine 4 := unpackMachine4 8508669217
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc8ccd00c033003c4fcd
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3fe0fcc0fe30fb33e3cfb0fe
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 21308669217
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff23f34cf20fc83f100c03f003c4ccd
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcff8ffe0fcccfe30f80fec3f83fe
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 8508677217
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e3334fcd0fc80f100c0c303cc00cd
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00f03f83f3003c30f
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 21308677217
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ccd0f34fcd3fc00f100c0cf00fc03f1
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3ff83f303f8cfe0ffb03f
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 828693257
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fcccfe30f80fe0ff8ccd3f340f100c030c0fc43f2
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 828693457
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ccd3f34cf100c033c03c4ff1
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfef0f80fe33f83fe
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 14908717217
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ccd0f34fcd03c4cf100c0cf03fc0ff1
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffffe0ccc3f3f3f83fef0f80fe33f8ffe
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 828733337
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3e03f83f233f4ffd30fbfccfc33cccf0300300030c0c3c300f1
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 828733377
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fccc3e3ff43f23cfbfcc03c7f0c00c3c0cf330cfd
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 828733477
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303efc0f83ffd00fc80ff23fff000f1000c0f0fc3cff033fd
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3ffe3fffbfffe3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 828733537
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f83fe3ff8c3e33f4ffd0fc80fe
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 828733577
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f333f8c3e03f83fe3ff40f133f7cfc00c3c3cfff03f2
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 828749217
noncomputable def c1564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f30ff8cfef3f8ffef0f83f230f8cfd00c00f13ff40fe
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1564t⟩
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  decide +kernel
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 828773397
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f4ffd0fc8cf100c03cc03c4ff1
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfffe0ccc3fe03f8cfef3f8ffe
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 828773437
noncomputable def c1566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3e03f8ffd33f7cfd0fcbffc0ff0ffc33f0030f0c3c3cf3f00f1
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1566t⟩
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  decide +kernel
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 3516693217
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc34f3000c0c300cc00f1
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333cf3ecf343f230f80fe
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 3516773217
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc703dc3f4ff000c0cf00fc00f1
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ff83f3333ccfe0fc8c3e03f83fe
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 8636645397
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc333cf83f230f80fefc3030c3c30c0c00c000cf0300f1
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33fff3003fcf33ccff330fccc0f
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 8636645457
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f83f230f8cf100c033c03c4ff1
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333cffe33fbcfe0ffbffe
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 15036645237
noncomputable def c1571tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330cc3333cccc033c0c00c303000300cc
noncomputable def c1571tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c43f2cfcb0f13f33fcc03c4cf1
noncomputable def c1571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1571tll c1571tlr
noncomputable def c1571trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff83fecff8ffec3f8cfe30fbc3e03fbcfe
noncomputable def c1571trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffcfccff3ffcfcff
noncomputable def c1571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1571trl c1571trr
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1571t⟩
theorem c1571tll_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tll.values = true := by
  decide +kernel
theorem c1571tlr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tlr.values = true := by
  decide +kernel
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1571tll c1571tlr (by decide +kernel) c1571tll_closed c1571tlr_closed
theorem c1571trl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571trl.values = true := by
  decide +kernel
theorem c1571trr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571trr.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1571trl c1571trr (by decide +kernel) c1571trl_closed c1571trr_closed
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 15036645277
noncomputable def c1572t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc303e003f80ff33c3c803f2000c0f0cc003c7c03e
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1572t⟩
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 2) c1572t.values = true := by
  decide +kernel
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 15036645337
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333fcf3e0fc8c3e03fbfccfc33cccf0300300030c0c3c300f1
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 15036645377
noncomputable def c1574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc0fe30f8f3e0fcffcc03c7f0c00c3c0cf3303f2
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1574t⟩
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  decide +kernel
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 15036645477
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef0c83f230fbffc00c3c3cf3f00f1
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcccfff3fcffe33fbcfe0ffbffe
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 15036645537
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ff83f333fccfe0fc8c3e03f83fe
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 15036645577
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff8cfe0ff83f330f80f10fcbcfc00c3c3cfff00fe
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 15036645597
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc3e03f83f3fff00f100c3c3cf3f03f2
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 21436645397
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f8cfe0fc8c3e3cf8fcc03c4ccc00c00f00f303f1
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcff3f0fccf33ff83330fcc33f
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part181
