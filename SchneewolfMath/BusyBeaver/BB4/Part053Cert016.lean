import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c1236M : Machine 4 := unpackMachine4 12723845207
noncomputable def c1236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe3c08cc23f0833100003c000c4c02
noncomputable def c1236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33f0f330cf3333ccf3f3
noncomputable def c1236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1236tl c1236tr
noncomputable def c1236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1236t⟩
theorem c1236tl_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tl.values = true := by
  decide +kernel
theorem c1236tr_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236tr.values = true := by
  decide +kernel
theorem c1236t_closed : every (GhostNGram.checkLocal c1236M c1236S 1) c1236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1236tl c1236tr (by decide +kernel) c1236tl_closed c1236tr_closed
noncomputable def c1236 : VerifiedNonhalting4 := ⟨c1236M,
  GhostNGram.check_neverHalts c1236M c1236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1236t_closed)⟩
noncomputable def c1237M : Machine 4 := unpackMachine4 12727093207
noncomputable def c1237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f8f023308fc20fc43cd000030000c4c02
noncomputable def c1237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf3ccf0f3c0ccc33cccf3f3
noncomputable def c1237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1237tl c1237tr
noncomputable def c1237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1237t⟩
theorem c1237tl_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tl.values = true := by
  decide +kernel
theorem c1237tr_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237tr.values = true := by
  decide +kernel
theorem c1237t_closed : every (GhostNGram.checkLocal c1237M c1237S 1) c1237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1237tl c1237tr (by decide +kernel) c1237tl_closed c1237tr_closed
noncomputable def c1237 : VerifiedNonhalting4 := ⟨c1237M,
  GhostNGram.check_neverHalts c1237M c1237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1237t_closed)⟩
noncomputable def c1238M : Machine 4 := unpackMachine4 12727173207
noncomputable def c1238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc203f8c023c08cc20cc43f100003c000c43fd
noncomputable def c1238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fccccf333ffb03330cf0f3
noncomputable def c1238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1238tl c1238tr
noncomputable def c1238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1238t⟩
theorem c1238tl_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tl.values = true := by
  decide +kernel
theorem c1238tr_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238tr.values = true := by
  decide +kernel
theorem c1238t_closed : every (GhostNGram.checkLocal c1238M c1238S 1) c1238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1238tl c1238tr (by decide +kernel) c1238tl_closed c1238tr_closed
noncomputable def c1238 : VerifiedNonhalting4 := ⟨c1238M,
  GhostNGram.check_neverHalts c1238M c1238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1238t_closed)⟩
noncomputable def c1239M : Machine 4 := unpackMachine4 15232693207
noncomputable def c1239t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc30020c308c033000c4000d000003000cc000c00d
noncomputable def c1239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c1239t⟩
theorem c1239t_closed : every (GhostNGram.checkLocal c1239M c1239S 2) c1239t.values = true := by
  decide +kernel
noncomputable def c1239 : VerifiedNonhalting4 := ⟨c1239M,
  GhostNGram.check_neverHalts c1239M c1239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1239t_closed)⟩
noncomputable def c1240M : Machine 4 := unpackMachine4 15232709207
noncomputable def c1240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03300fccc2030b0c200cf002c034002c0c400030000310034c02
noncomputable def c1240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1240t⟩
theorem c1240t_closed : every (GhostNGram.checkLocal c1240M c1240S 1) c1240t.values = true := by
  decide +kernel
noncomputable def c1240 : VerifiedNonhalting4 := ⟨c1240M,
  GhostNGram.check_neverHalts c1240M c1240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1240t_closed)⟩
noncomputable def c1241M : Machine 4 := unpackMachine4 15255117207
noncomputable def c1241t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3033300fc30c200338c03300cc4c00d000033000000c43002
noncomputable def c1241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1241t⟩
theorem c1241t_closed : every (GhostNGram.checkLocal c1241M c1241S 2) c1241t.values = true := by
  decide +kernel
noncomputable def c1241 : VerifiedNonhalting4 := ⟨c1241M,
  GhostNGram.check_neverHalts c1241M c1241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1241t_closed)⟩
noncomputable def c1242M : Machine 4 := unpackMachine4 15261517207
noncomputable def c1242tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c00cc0333000c3003c00000003000cc0033c00
noncomputable def c1242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf008c30d0c008cc0d00034c00d03034030d
noncomputable def c1242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1242tll c1242tlr
noncomputable def c1242trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc33300cc3033030cc00ce0c3080cc20f3080033
noncomputable def c1242trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfccc3f00cfcc03f00cccc333000fc0c3f
noncomputable def c1242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c1242trl c1242trr
noncomputable def c1242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c1242tl c1242tr
noncomputable def c1242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1242t⟩
theorem c1242tll_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tll.values = true := by
  decide +kernel
theorem c1242tlr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tlr.values = true := by
  decide +kernel
theorem c1242tl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1242tll c1242tlr (by decide +kernel) c1242tll_closed c1242tlr_closed
theorem c1242trl_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trl.values = true := by
  decide +kernel
theorem c1242trr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242trr.values = true := by
  decide +kernel
theorem c1242tr_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c1242trl c1242trr (by decide +kernel) c1242trl_closed c1242trr_closed
theorem c1242t_closed : every (GhostNGram.checkLocal c1242M c1242S 2) c1242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c1242tl c1242tr (by decide +kernel) c1242tl_closed c1242tr_closed
noncomputable def c1242 : VerifiedNonhalting4 := ⟨c1242M,
  GhostNGram.check_neverHalts c1242M c1242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1242t_closed)⟩
noncomputable def c1243M : Machine 4 := unpackMachine4 15287117207
noncomputable def c1243tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc73f000cf0333c00f0033c00000003000cc0003f00
noncomputable def c1243tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0233c3403cd0c008cc0d00034c00d030340f0d
noncomputable def c1243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1243tll c1243tlr
noncomputable def c1243trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33000ccc0330c0cc00fe0c3080cc20f30830fe
noncomputable def c1243trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f030fccc3f03cfc003f0f0cc0f3333cccc03f
noncomputable def c1243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c1243trl c1243trr
noncomputable def c1243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c1243tl c1243tr
noncomputable def c1243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1243t⟩
theorem c1243tll_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tll.values = true := by
  decide +kernel
theorem c1243tlr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tlr.values = true := by
  decide +kernel
theorem c1243tl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1243tll c1243tlr (by decide +kernel) c1243tll_closed c1243tlr_closed
theorem c1243trl_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trl.values = true := by
  decide +kernel
theorem c1243trr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243trr.values = true := by
  decide +kernel
theorem c1243tr_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c1243trl c1243trr (by decide +kernel) c1243trl_closed c1243trr_closed
theorem c1243t_closed : every (GhostNGram.checkLocal c1243M c1243S 2) c1243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c1243tl c1243tr (by decide +kernel) c1243tl_closed c1243tr_closed
noncomputable def c1243 : VerifiedNonhalting4 := ⟨c1243M,
  GhostNGram.check_neverHalts c1243M c1243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1243t_closed)⟩
noncomputable def c1244M : Machine 4 := unpackMachine4 15255157207
noncomputable def c1244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dccc4f31fcc70310000c0000c4331
noncomputable def c1244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03330cc0ce3008cc2f30b0ce
noncomputable def c1244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1244tl c1244tr
noncomputable def c1244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1244t⟩
theorem c1244tl_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tl.values = true := by
  decide +kernel
theorem c1244tr_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244tr.values = true := by
  decide +kernel
theorem c1244t_closed : every (GhostNGram.checkLocal c1244M c1244S 1) c1244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1244tl c1244tr (by decide +kernel) c1244tl_closed c1244tr_closed
noncomputable def c1244 : VerifiedNonhalting4 := ⟨c1244M,
  GhostNGram.check_neverHalts c1244M c1244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1244t_closed)⟩
noncomputable def c1245M : Machine 4 := unpackMachine4 15261557207
noncomputable def c1245tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3308c0ce0c008033d03cf430c2000c433c00ff0030c00000330000f300c03d
noncomputable def c1245tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f0ffcc3cf30cfccc03f03ccc03330ccccc03300f380fcecc0cc30f3
noncomputable def c1245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c1245tl c1245tr
noncomputable def c1245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1245t⟩
theorem c1245tl_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tl.values = true := by
  decide +kernel
theorem c1245tr_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245tr.values = true := by
  decide +kernel
theorem c1245t_closed : every (GhostNGram.checkLocal c1245M c1245S 2) c1245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c1245tl c1245tr (by decide +kernel) c1245tl_closed c1245tr_closed
noncomputable def c1245 : VerifiedNonhalting4 := ⟨c1245M,
  GhostNGram.check_neverHalts c1245M c1245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1245t_closed)⟩
noncomputable def c1246M : Machine 4 := unpackMachine4 15232773207
noncomputable def c1246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3310f3033cc0000c730c00000330000c3000cc0
noncomputable def c1246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfcc033300fc30c200cf4c33d0c0083cc2
noncomputable def c1246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1246tl c1246tr
noncomputable def c1246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1246t⟩
theorem c1246tl_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tl.values = true := by
  decide +kernel
theorem c1246tr_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246tr.values = true := by
  decide +kernel
theorem c1246t_closed : every (GhostNGram.checkLocal c1246M c1246S 2) c1246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1246tl c1246tr (by decide +kernel) c1246tl_closed c1246tr_closed
noncomputable def c1246 : VerifiedNonhalting4 := ⟨c1246M,
  GhostNGram.check_neverHalts c1246M c1246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1246t_closed)⟩
noncomputable def c1247M : Machine 4 := unpackMachine4 15235981207
noncomputable def c1247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7c3103c70f100c703100030003000c31
noncomputable def c1247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc0ef03b033f008cc200f703d300bcc2
noncomputable def c1247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1247tl c1247tr
noncomputable def c1247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1247t⟩
theorem c1247tl_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tl.values = true := by
  decide +kernel
theorem c1247tr_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247tr.values = true := by
  decide +kernel
theorem c1247t_closed : every (GhostNGram.checkLocal c1247M c1247S 1) c1247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1247tl c1247tr (by decide +kernel) c1247tl_closed c1247tr_closed
noncomputable def c1247 : VerifiedNonhalting4 := ⟨c1247M,
  GhostNGram.check_neverHalts c1247M c1247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1247t_closed)⟩
noncomputable def c1248M : Machine 4 := unpackMachine4 15239181207
noncomputable def c1248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c70310000c0000c40f1
noncomputable def c1248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc0ec0cfcc2c0f4c023308c0e
noncomputable def c1248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1248tl c1248tr
noncomputable def c1248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1248t⟩
theorem c1248tl_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tl.values = true := by
  decide +kernel
theorem c1248tr_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248tr.values = true := by
  decide +kernel
theorem c1248t_closed : every (GhostNGram.checkLocal c1248M c1248S 1) c1248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1248tl c1248tr (by decide +kernel) c1248tl_closed c1248tr_closed
noncomputable def c1248 : VerifiedNonhalting4 := ⟨c1248M,
  GhostNGram.check_neverHalts c1248M c1248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1248t_closed)⟩
noncomputable def c1249M : Machine 4 := unpackMachine4 15242381207
noncomputable def c1249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303dc008cf1f3c403dc0c40f10000c0000c70f1
noncomputable def c1249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc033c0cc03ff308c0e030b0c2330bc0e
noncomputable def c1249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1249tl c1249tr
noncomputable def c1249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1249t⟩
theorem c1249tl_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tl.values = true := by
  decide +kernel
theorem c1249tr_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249tr.values = true := by
  decide +kernel
theorem c1249t_closed : every (GhostNGram.checkLocal c1249M c1249S 1) c1249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1249tl c1249tr (by decide +kernel) c1249tl_closed c1249tr_closed
noncomputable def c1249 : VerifiedNonhalting4 := ⟨c1249M,
  GhostNGram.check_neverHalts c1249M c1249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1249t_closed)⟩
noncomputable def c1250M : Machine 4 := unpackMachine4 15245581207
noncomputable def c1250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c70310000c0000c40f1
noncomputable def c1250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc0ec0cfcc2c0f4c023308c0e
noncomputable def c1250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1250tl c1250tr
noncomputable def c1250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1250t⟩
theorem c1250tl_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tl.values = true := by
  decide +kernel
theorem c1250tr_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250tr.values = true := by
  decide +kernel
theorem c1250t_closed : every (GhostNGram.checkLocal c1250M c1250S 1) c1250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1250tl c1250tr (by decide +kernel) c1250tl_closed c1250tr_closed
noncomputable def c1250 : VerifiedNonhalting4 := ⟨c1250M,
  GhostNGram.check_neverHalts c1250M c1250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1250t_closed)⟩
noncomputable def c1251M : Machine 4 := unpackMachine4 15258381207
noncomputable def c1251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c008cf100f703dc0c40f10000c0000c70f1
noncomputable def c1251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ffc0e00cf033003b00e030b0c23308c0e
noncomputable def c1251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1251tl c1251tr
noncomputable def c1251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1251t⟩
theorem c1251tl_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tl.values = true := by
  decide +kernel
theorem c1251tr_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251tr.values = true := by
  decide +kernel
theorem c1251t_closed : every (GhostNGram.checkLocal c1251M c1251S 1) c1251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1251tl c1251tr (by decide +kernel) c1251tl_closed c1251tr_closed
noncomputable def c1251 : VerifiedNonhalting4 := ⟨c1251M,
  GhostNGram.check_neverHalts c1251M c1251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1251t_closed)⟩
noncomputable def c1252M : Machine 4 := unpackMachine4 15271181207
noncomputable def c1252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c70310000c0000c7c31
noncomputable def c1252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30fbc3ec0cccc2c0f4c02f00bcc2
noncomputable def c1252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1252tl c1252tr
noncomputable def c1252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1252t⟩
theorem c1252tl_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tl.values = true := by
  decide +kernel
theorem c1252tr_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252tr.values = true := by
  decide +kernel
theorem c1252t_closed : every (GhostNGram.checkLocal c1252M c1252S 1) c1252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1252tl c1252tr (by decide +kernel) c1252tl_closed c1252tr_closed
noncomputable def c1252 : VerifiedNonhalting4 := ⟨c1252M,
  GhostNGram.check_neverHalts c1252M c1252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1252t_closed)⟩
noncomputable def c1253M : Machine 4 := unpackMachine4 15274381207
noncomputable def c1253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc3c4cf1f3c70310000c0000c40f1
noncomputable def c1253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3ec0cfcc2300bc023308c3e
noncomputable def c1253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1253tl c1253tr
noncomputable def c1253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1253t⟩
theorem c1253tl_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tl.values = true := by
  decide +kernel
theorem c1253tr_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253tr.values = true := by
  decide +kernel
theorem c1253t_closed : every (GhostNGram.checkLocal c1253M c1253S 1) c1253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1253tl c1253tr (by decide +kernel) c1253tl_closed c1253tr_closed
noncomputable def c1253 : VerifiedNonhalting4 := ⟨c1253M,
  GhostNGram.check_neverHalts c1253M c1253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1253t_closed)⟩
noncomputable def c1254M : Machine 4 := unpackMachine4 15232789207
noncomputable def c1254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccc2030b0c2c0cc03dc0f40310000c00c0c4c02
noncomputable def c1254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1254t⟩
theorem c1254t_closed : every (GhostNGram.checkLocal c1254M c1254S 1) c1254t.values = true := by
  decide +kernel
noncomputable def c1254 : VerifiedNonhalting4 := ⟨c1254M,
  GhostNGram.check_neverHalts c1254M c1254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1254t_closed)⟩
noncomputable def c1255M : Machine 4 := unpackMachine4 15274397207
noncomputable def c1255tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03e0c3fbf0c20c308f0c23c0fbc03d0c0080031000033000300f7f002
noncomputable def c1255tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03f0c3ccf0f3fc3cff3fe300cc33fefc3f803fe3cffbc033
noncomputable def c1255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1255tl c1255tr
noncomputable def c1255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1255t⟩
theorem c1255tl_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tl.values = true := by
  decide +kernel
theorem c1255tr_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255tr.values = true := by
  decide +kernel
theorem c1255t_closed : every (GhostNGram.checkLocal c1255M c1255S 2) c1255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1255tl c1255tr (by decide +kernel) c1255tl_closed c1255tr_closed
noncomputable def c1255 : VerifiedNonhalting4 := ⟨c1255M,
  GhostNGram.check_neverHalts c1255M c1255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1255t_closed)⟩
noncomputable def c1256M : Machine 4 := unpackMachine4 19075845327
noncomputable def c1256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03330cc0ce330bcc2c338c0230c7c3100c4000c00000cc0c7c02
noncomputable def c1256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1256t⟩
theorem c1256t_closed : every (GhostNGram.checkLocal c1256M c1256S 1) c1256t.values = true := by
  decide +kernel
noncomputable def c1256 : VerifiedNonhalting4 := ⟨c1256M,
  GhostNGram.check_neverHalts c1256M c1256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1256t_closed)⟩
noncomputable def c1257M : Machine 4 := unpackMachine4 19075845527
noncomputable def c1257tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31c0c4331ccc403c00000c0c300031
noncomputable def c1257tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03330cc0ce3008cc2f30b0ce
noncomputable def c1257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1257tl c1257tr
noncomputable def c1257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1257t⟩
theorem c1257tl_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tl.values = true := by
  decide +kernel
theorem c1257tr_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257tr.values = true := by
  decide +kernel
theorem c1257t_closed : every (GhostNGram.checkLocal c1257M c1257S 1) c1257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1257tl c1257tr (by decide +kernel) c1257tl_closed c1257tr_closed
noncomputable def c1257 : VerifiedNonhalting4 := ⟨c1257M,
  GhostNGram.check_neverHalts c1257M c1257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1257t_closed)⟩
noncomputable def c1258M : Machine 4 := unpackMachine4 19079093207
noncomputable def c1258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff03330cc0ce330bcc2c338c02f0c400dc0c4000c00003130c7c02
noncomputable def c1258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1258t⟩
theorem c1258t_closed : every (GhostNGram.checkLocal c1258M c1258S 1) c1258t.values = true := by
  decide +kernel
noncomputable def c1258 : VerifiedNonhalting4 := ⟨c1258M,
  GhostNGram.check_neverHalts c1258M c1258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1258t_closed)⟩
noncomputable def c1259M : Machine 4 := unpackMachine4 19079173207
noncomputable def c1259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f310cc73313cc403100000c0c303031
noncomputable def c1259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03330cc0ce3008cc2f30b0ce
noncomputable def c1259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1259tl c1259tr
noncomputable def c1259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1259t⟩
theorem c1259tl_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tl.values = true := by
  decide +kernel
theorem c1259tr_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259tr.values = true := by
  decide +kernel
theorem c1259t_closed : every (GhostNGram.checkLocal c1259M c1259S 1) c1259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1259tl c1259tr (by decide +kernel) c1259tl_closed c1259tr_closed
noncomputable def c1259 : VerifiedNonhalting4 := ⟨c1259M,
  GhostNGram.check_neverHalts c1259M c1259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1259t_closed)⟩
noncomputable def c1260M : Machine 4 := unpackMachine4 19091861207
noncomputable def c1260t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33033300fc30c230338c03300cc40c0d000003300000c43002
noncomputable def c1260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1260t⟩
theorem c1260t_closed : every (GhostNGram.checkLocal c1260M c1260S 2) c1260t.values = true := by
  decide +kernel
noncomputable def c1260 : VerifiedNonhalting4 := ⟨c1260M,
  GhostNGram.check_neverHalts c1260M c1260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1260t_closed)⟩
noncomputable def c1261M : Machine 4 := unpackMachine4 19091893207
noncomputable def c1261tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f38c033333383cc230338c3ce0f0080c0d0c0083f00000003300000c430c2
noncomputable def c1261tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cfccf3f300ff33f3cffcccc3fcc3cccf33cfcccc333330cf3c33ccccf3cf3
noncomputable def c1261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c1261tl c1261tr
noncomputable def c1261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1261t⟩
theorem c1261tl_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tl.values = true := by
  decide +kernel
theorem c1261tr_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261tr.values = true := by
  decide +kernel
theorem c1261t_closed : every (GhostNGram.checkLocal c1261M c1261S 2) c1261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c1261tl c1261tr (by decide +kernel) c1261tl_closed c1261tr_closed
noncomputable def c1261 : VerifiedNonhalting4 := ⟨c1261M,
  GhostNGram.check_neverHalts c1261M c1261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1261t_closed)⟩
noncomputable def c1262M : Machine 4 := unpackMachine4 19091901207
noncomputable def c1262tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f38c033333383cc230338c3ce0f0080c0d0c0083f00000003300000c430c2
noncomputable def c1262tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cfccf3f300ff33f3cffcccc3fcc3cccf33cfcccc333330cf3c33ccccf3cf3
noncomputable def c1262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c1262tl c1262tr
noncomputable def c1262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1262t⟩
theorem c1262tl_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tl.values = true := by
  decide +kernel
theorem c1262tr_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262tr.values = true := by
  decide +kernel
theorem c1262t_closed : every (GhostNGram.checkLocal c1262M c1262S 2) c1262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c1262tl c1262tr (by decide +kernel) c1262tl_closed c1262tr_closed
noncomputable def c1262 : VerifiedNonhalting4 := ⟨c1262M,
  GhostNGram.check_neverHalts c1262M c1262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1262t_closed)⟩
noncomputable def c1263M : Machine 4 := unpackMachine4 19091933207
noncomputable def c1263t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fcc0ce300cf3033030f43002000003300000c430c2
noncomputable def c1263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1263t⟩
theorem c1263t_closed : every (GhostNGram.checkLocal c1263M c1263S 2) c1263t.values = true := by
  decide +kernel
noncomputable def c1263 : VerifiedNonhalting4 := ⟨c1263M,
  GhostNGram.check_neverHalts c1263M c1263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1263t_closed)⟩
noncomputable def c1264M : Machine 4 := unpackMachine4 19091941207
noncomputable def c1264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3d3f0f4f331fccc40c3dfcc0000310000033003cc003331
noncomputable def c1264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fcc033cc0ccc03ffc308c0ce0c00830c23c30bc0ce
noncomputable def c1264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261181) c1264tl c1264tr
noncomputable def c1264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c1264t⟩
theorem c1264tl_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tl.values = true := by
  decide +kernel
theorem c1264tr_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264tr.values = true := by
  decide +kernel
theorem c1264t_closed : every (GhostNGram.checkLocal c1264M c1264S 2) c1264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261181) c1264tl c1264tr (by decide +kernel) c1264tl_closed c1264tr_closed
noncomputable def c1264 : VerifiedNonhalting4 := ⟨c1264M,
  GhostNGram.check_neverHalts c1264M c1264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1264t_closed)⟩
noncomputable def c1265M : Machine 4 := unpackMachine4 19091973207
noncomputable def c1265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfce33338c3ce0f3083c020c308c0ce030f4003100cc43f00000003300003003002
noncomputable def c1265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f330fcc33fcffcf3cf3ccfccc03fcfccf333333ccf3c33cc0cccc3330ccf30f3
noncomputable def c1265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1265tl c1265tr
noncomputable def c1265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1265t⟩
theorem c1265tl_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tl.values = true := by
  decide +kernel
theorem c1265tr_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265tr.values = true := by
  decide +kernel
theorem c1265t_closed : every (GhostNGram.checkLocal c1265M c1265S 2) c1265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1265tl c1265tr (by decide +kernel) c1265tl_closed c1265tr_closed
noncomputable def c1265 : VerifiedNonhalting4 := ⟨c1265M,
  GhostNGram.check_neverHalts c1265M c1265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1265t_closed)⟩
noncomputable def c1266M : Machine 4 := unpackMachine4 19095045207
noncomputable def c1266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0ccc330338cc2f30b0cefcc73313cc703100000310cc4c02
noncomputable def c1266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1266t⟩
theorem c1266t_closed : every (GhostNGram.checkLocal c1266M c1266S 1) c1266t.values = true := by
  decide +kernel
noncomputable def c1266 : VerifiedNonhalting4 := ⟨c1266M,
  GhostNGram.check_neverHalts c1266M c1266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1266t_closed)⟩
noncomputable def c1267M : Machine 4 := unpackMachine4 19123893207
noncomputable def c1267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f8ccfe0f00830c20f308003103c3433c0000000c000ff003002
noncomputable def c1267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3f33cff33f3cffccc03fcf0cccf33300cf3033330cf3f33
noncomputable def c1267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c1267tl c1267tr
noncomputable def c1267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c1267t⟩
theorem c1267tl_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tl.values = true := by
  decide +kernel
theorem c1267tr_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267tr.values = true := by
  decide +kernel
theorem c1267t_closed : every (GhostNGram.checkLocal c1267M c1267S 2) c1267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c1267tl c1267tr (by decide +kernel) c1267tl_closed c1267tr_closed
noncomputable def c1267 : VerifiedNonhalting4 := ⟨c1267M,
  GhostNGram.check_neverHalts c1267M c1267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1267t_closed)⟩
noncomputable def c1268M : Machine 4 := unpackMachine4 19123933207
noncomputable def c1268t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fcc0fe300cf303303cf430020000033c0000c430c2
noncomputable def c1268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1268t⟩
theorem c1268t_closed : every (GhostNGram.checkLocal c1268M c1268S 2) c1268t.values = true := by
  decide +kernel
noncomputable def c1268 : VerifiedNonhalting4 := ⟨c1268M,
  GhostNGram.check_neverHalts c1268M c1268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1268t_closed)⟩
noncomputable def c1269M : Machine 4 := unpackMachine4 19123973207
noncomputable def c1269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c200cc40f3d0c0083fc0000000cc00cf000031
noncomputable def c1269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cff3ff3300ff3033303f8cffe300cf33f3
noncomputable def c1269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c1269tl c1269tr
noncomputable def c1269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1269t⟩
theorem c1269tl_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tl.values = true := by
  decide +kernel
theorem c1269tr_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269tr.values = true := by
  decide +kernel
theorem c1269t_closed : every (GhostNGram.checkLocal c1269M c1269S 2) c1269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c1269tl c1269tr (by decide +kernel) c1269tl_closed c1269tr_closed
noncomputable def c1269 : VerifiedNonhalting4 := ⟨c1269M,
  GhostNGram.check_neverHalts c1269M c1269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1269t_closed)⟩
noncomputable def c1270M : Machine 4 := unpackMachine4 21635861207
noncomputable def c1270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c31f0c40f1f30003100030003303031
noncomputable def c1270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffcc2303b033300bc02cc34f0dfc34cc2
noncomputable def c1270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1270tl c1270tr
noncomputable def c1270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1270t⟩
theorem c1270tl_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tl.values = true := by
  decide +kernel
theorem c1270tr_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270tr.values = true := by
  decide +kernel
theorem c1270t_closed : every (GhostNGram.checkLocal c1270M c1270S 1) c1270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1270tl c1270tr (by decide +kernel) c1270tl_closed c1270tr_closed
noncomputable def c1270 : VerifiedNonhalting4 := ⟨c1270M,
  GhostNGram.check_neverHalts c1270M c1270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1270t_closed)⟩
noncomputable def c1271M : Machine 4 := unpackMachine4 21661461207
noncomputable def c1271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcc0e3008cc2c0cc33103c4cc000000c000c430d
noncomputable def c1271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1271t⟩
theorem c1271t_closed : every (GhostNGram.checkLocal c1271M c1271S 1) c1271t.values = true := by
  decide +kernel
noncomputable def c1271 : VerifiedNonhalting4 := ⟨c1271M,
  GhostNGram.check_neverHalts c1271M c1271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1271t_closed)⟩
noncomputable def c1272M : Machine 4 := unpackMachine4 21667861207
noncomputable def c1272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf03f330b30d3008c3e303703103c4cc00003c0000c430d
noncomputable def c1272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1272t⟩
theorem c1272t_closed : every (GhostNGram.checkLocal c1272M c1272S 1) c1272t.values = true := by
  decide +kernel
noncomputable def c1272 : VerifiedNonhalting4 := ⟨c1272M,
  GhostNGram.check_neverHalts c1272M c1272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1272t_closed)⟩
noncomputable def c1273M : Machine 4 := unpackMachine4 21693461207
noncomputable def c1273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080f10fc430d3f000310000cc00f00331
noncomputable def c1273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3ffb0333f08c3e33fb03f
noncomputable def c1273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1273tl c1273tr
noncomputable def c1273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1273t⟩
theorem c1273tl_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tl.values = true := by
  decide +kernel
theorem c1273tr_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273tr.values = true := by
  decide +kernel
theorem c1273t_closed : every (GhostNGram.checkLocal c1273M c1273S 1) c1273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1273tl c1273tr (by decide +kernel) c1273tl_closed c1273tr_closed
noncomputable def c1273 : VerifiedNonhalting4 := ⟨c1273M,
  GhostNGram.check_neverHalts c1273M c1273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1273t_closed)⟩
noncomputable def c1274M : Machine 4 := unpackMachine4 21632693207
noncomputable def c1274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308c023c080310000cc03f0030d
noncomputable def c1274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff3f3c0cf333c3cf03f
noncomputable def c1274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1274tl c1274tr
noncomputable def c1274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1274t⟩
theorem c1274tl_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tl.values = true := by
  decide +kernel
theorem c1274tr_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274tr.values = true := by
  decide +kernel
theorem c1274t_closed : every (GhostNGram.checkLocal c1274M c1274S 1) c1274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1274tl c1274tr (by decide +kernel) c1274tl_closed c1274tr_closed
noncomputable def c1274 : VerifiedNonhalting4 := ⟨c1274M,
  GhostNGram.check_neverHalts c1274M c1274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1274t_closed)⟩
noncomputable def c1275M : Machine 4 := unpackMachine4 21632709207
noncomputable def c1275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x308cc20008c023c080310cc4cc000000c03f0030d
noncomputable def c1275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff0f3cfcc33300cf033cccc03f
noncomputable def c1275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1275tl c1275tr
noncomputable def c1275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1275t⟩
theorem c1275tl_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tl.values = true := by
  decide +kernel
theorem c1275tr_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275tr.values = true := by
  decide +kernel
theorem c1275t_closed : every (GhostNGram.checkLocal c1275M c1275S 1) c1275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1275tl c1275tr (by decide +kernel) c1275tl_closed c1275tr_closed
noncomputable def c1275 : VerifiedNonhalting4 := ⟨c1275M,
  GhostNGram.check_neverHalts c1275M c1275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1275t_closed)⟩
noncomputable def c1276M : Machine 4 := unpackMachine4 21632717207
noncomputable def c1276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2330830d3008f023f0003100000c03300331
noncomputable def c1276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33fc3cf3f300cf033cccc03f
noncomputable def c1276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1276tl c1276tr
noncomputable def c1276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1276t⟩
theorem c1276tl_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tl.values = true := by
  decide +kernel
theorem c1276tr_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276tr.values = true := by
  decide +kernel
theorem c1276t_closed : every (GhostNGram.checkLocal c1276M c1276S 1) c1276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1276tl c1276tr (by decide +kernel) c1276tl_closed c1276tr_closed
noncomputable def c1276 : VerifiedNonhalting4 := ⟨c1276M,
  GhostNGram.check_neverHalts c1276M c1276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1276t_closed)⟩
noncomputable def c1277M : Machine 4 := unpackMachine4 21635941207
noncomputable def c1277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf130c7c3133c7cc000030003300031
noncomputable def c1277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff30bc0ec0cfc023cf7f3d3008cc2
noncomputable def c1277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1277tl c1277tr
noncomputable def c1277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1277t⟩
theorem c1277tl_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tl.values = true := by
  decide +kernel
theorem c1277tr_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277tr.values = true := by
  decide +kernel
theorem c1277t_closed : every (GhostNGram.checkLocal c1277M c1277S 1) c1277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1277tl c1277tr (by decide +kernel) c1277tl_closed c1277tr_closed
noncomputable def c1277 : VerifiedNonhalting4 := ⟨c1277M,
  GhostNGram.check_neverHalts c1277M c1277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1277t_closed)⟩
noncomputable def c1278M : Machine 4 := unpackMachine4 21667941207
noncomputable def c1278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4cf1f3c4c3df3000310003c003303c31
noncomputable def c1278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff30bc3ec0cfc023cf7f3d3008cc2
noncomputable def c1278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1278tl c1278tr
noncomputable def c1278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1278t⟩
theorem c1278tl_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tl.values = true := by
  decide +kernel
theorem c1278tr_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278tr.values = true := by
  decide +kernel
theorem c1278t_closed : every (GhostNGram.checkLocal c1278M c1278S 1) c1278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1278tl c1278tr (by decide +kernel) c1278tl_closed c1278tr_closed
noncomputable def c1278 : VerifiedNonhalting4 := ⟨c1278M,
  GhostNGram.check_neverHalts c1278M c1278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1278t_closed)⟩
noncomputable def c1279M : Machine 4 := unpackMachine4 21651957207
noncomputable def c1279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc23f000310000300330033d
noncomputable def c1279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c1279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1279tl c1279tr
noncomputable def c1279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1279t⟩
theorem c1279tl_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tl.values = true := by
  decide +kernel
theorem c1279tr_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279tr.values = true := by
  decide +kernel
theorem c1279t_closed : every (GhostNGram.checkLocal c1279M c1279S 1) c1279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1279tl c1279tr (by decide +kernel) c1279tl_closed c1279tr_closed
noncomputable def c1279 : VerifiedNonhalting4 := ⟨c1279M,
  GhostNGram.check_neverHalts c1279M c1279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1279t_closed)⟩
noncomputable def c1280M : Machine 4 := unpackMachine4 21661557207
noncomputable def c1280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc20f380c23008f0233080310cc4cc000000c03f0033d
noncomputable def c1280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff3f33fcf0f30ccf33333cc03f
noncomputable def c1280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1280tl c1280tr
noncomputable def c1280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1280t⟩
theorem c1280tl_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tl.values = true := by
  decide +kernel
theorem c1280tr_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280tr.values = true := by
  decide +kernel
theorem c1280t_closed : every (GhostNGram.checkLocal c1280M c1280S 1) c1280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1280tl c1280tr (by decide +kernel) c1280tl_closed c1280tr_closed
noncomputable def c1280 : VerifiedNonhalting4 := ⟨c1280M,
  GhostNGram.check_neverHalts c1280M c1280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1280t_closed)⟩
noncomputable def c1281M : Machine 4 := unpackMachine4 21683957207
noncomputable def c1281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30083310cf4fc00000cc00f00031
noncomputable def c1281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccf33f083fec0ccff3
noncomputable def c1281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1281tl c1281tr
noncomputable def c1281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1281t⟩
theorem c1281tl_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tl.values = true := by
  decide +kernel
theorem c1281tr_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281tr.values = true := by
  decide +kernel
theorem c1281t_closed : every (GhostNGram.checkLocal c1281M c1281S 1) c1281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1281tl c1281tr (by decide +kernel) c1281tl_closed c1281tr_closed
noncomputable def c1281 : VerifiedNonhalting4 := ⟨c1281M,
  GhostNGram.check_neverHalts c1281M c1281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1281t_closed)⟩
noncomputable def c1282M : Machine 4 := unpackMachine4 21693557207
noncomputable def c1282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0833d3008cc23f000310000cc00f00331
noncomputable def c1282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0fccff30ffb03333cf03f
noncomputable def c1282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1282tl c1282tr
noncomputable def c1282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1282t⟩
theorem c1282tl_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tl.values = true := by
  decide +kernel
theorem c1282tr_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282tr.values = true := by
  decide +kernel
theorem c1282t_closed : every (GhostNGram.checkLocal c1282M c1282S 1) c1282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1282tl c1282tr (by decide +kernel) c1282tl_closed c1282tr_closed
noncomputable def c1282 : VerifiedNonhalting4 := ⟨c1282M,
  GhostNGram.check_neverHalts c1282M c1282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1282t_closed)⟩
noncomputable def c1283M : Machine 4 := unpackMachine4 21632773207
noncomputable def c1283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf020cc433d3008fc000000c03300031
noncomputable def c1283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f33f0b033cccf3f3
noncomputable def c1283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1283tl c1283tr
noncomputable def c1283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1283t⟩
theorem c1283tl_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tl.values = true := by
  decide +kernel
theorem c1283tr_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283tr.values = true := by
  decide +kernel
theorem c1283t_closed : every (GhostNGram.checkLocal c1283M c1283S 1) c1283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1283tl c1283tr (by decide +kernel) c1283tl_closed c1283tr_closed
noncomputable def c1283 : VerifiedNonhalting4 := ⟨c1283M,
  GhostNGram.check_neverHalts c1283M c1283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1283t_closed)⟩
noncomputable def c1284M : Machine 4 := unpackMachine4 21661581207
noncomputable def c1284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0233080f10cf4c023f0003100000c03300331
noncomputable def c1284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33fcccf0f33038f0ec0cf3f3
noncomputable def c1284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1284tl c1284tr
noncomputable def c1284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1284t⟩
theorem c1284tl_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tl.values = true := by
  decide +kernel
theorem c1284tr_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284tr.values = true := by
  decide +kernel
theorem c1284t_closed : every (GhostNGram.checkLocal c1284M c1284S 1) c1284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1284tl c1284tr (by decide +kernel) c1284tl_closed c1284tr_closed
noncomputable def c1284 : VerifiedNonhalting4 := ⟨c1284M,
  GhostNGram.check_neverHalts c1284M c1284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1284t_closed)⟩
noncomputable def c1285M : Machine 4 := unpackMachine4 21693581207
noncomputable def c1285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0233080f10cf4c023f000310000cc00f00331
noncomputable def c1285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03fccfc0ffcccf0f330f8f3ec0cf3f3
noncomputable def c1285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1285tl c1285tr
noncomputable def c1285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1285t⟩
theorem c1285tl_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tl.values = true := by
  decide +kernel
theorem c1285tr_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285tr.values = true := by
  decide +kernel
theorem c1285t_closed : every (GhostNGram.checkLocal c1285M c1285S 1) c1285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1285tl c1285tr (by decide +kernel) c1285tl_closed c1285tr_closed
noncomputable def c1285 : VerifiedNonhalting4 := ⟨c1285M,
  GhostNGram.check_neverHalts c1285M c1285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1285t_closed)⟩
noncomputable def c1286M : Machine 4 := unpackMachine4 21632789207
noncomputable def c1286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2330833d3008f023f0003100000c03300331
noncomputable def c1286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc33fccff0ffcfcc03fc0cf333c3cf03f
noncomputable def c1286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1286tl c1286tr
noncomputable def c1286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1286t⟩
theorem c1286tl_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tl.values = true := by
  decide +kernel
theorem c1286tr_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286tr.values = true := by
  decide +kernel
theorem c1286t_closed : every (GhostNGram.checkLocal c1286M c1286S 1) c1286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1286tl c1286tr (by decide +kernel) c1286tl_closed c1286tr_closed
noncomputable def c1286 : VerifiedNonhalting4 := ⟨c1286M,
  GhostNGram.check_neverHalts c1286M c1286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1286t_closed)⟩
noncomputable def c1287M : Machine 4 := unpackMachine4 21632797207
noncomputable def c1287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc20f0833d3008f023f000310000cc00f00331
noncomputable def c1287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ffc3cf3f3c0cf33303cf03f
noncomputable def c1287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1287tl c1287tr
noncomputable def c1287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1287t⟩
theorem c1287tl_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tl.values = true := by
  decide +kernel
theorem c1287tr_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287tr.values = true := by
  decide +kernel
theorem c1287t_closed : every (GhostNGram.checkLocal c1287M c1287S 1) c1287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1287tl c1287tr (by decide +kernel) c1287tl_closed c1287tr_closed
noncomputable def c1287 : VerifiedNonhalting4 := ⟨c1287M,
  GhostNGram.check_neverHalts c1287M c1287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1287t_closed)⟩
noncomputable def c1288M : Machine 4 := unpackMachine4 22931845327
noncomputable def c1288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccc2f03b03300c4cf1000000c3030c02
noncomputable def c1288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1288t⟩
theorem c1288t_closed : every (GhostNGram.checkLocal c1288M c1288S 1) c1288t.values = true := by
  decide +kernel
noncomputable def c1288 : VerifiedNonhalting4 := ⟨c1288M,
  GhostNGram.check_neverHalts c1288M c1288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1288t_closed)⟩
noncomputable def c1289M : Machine 4 := unpackMachine4 22931845367
noncomputable def c1289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc00ef03b03333c4c020000c0c00c4cc2
noncomputable def c1289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1289t⟩
theorem c1289t_closed : every (GhostNGram.checkLocal c1289M c1289S 1) c1289t.values = true := by
  decide +kernel
noncomputable def c1289 : VerifiedNonhalting4 := ⟨c1289M,
  GhostNGram.check_neverHalts c1289M c1289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1289t_closed)⟩
noncomputable def c1290M : Machine 4 := unpackMachine4 22931845387
noncomputable def c1290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0cc03ff038cc2303803330080f133c4c0c000000c00c40c2
noncomputable def c1290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1290t⟩
theorem c1290t_closed : every (GhostNGram.checkLocal c1290M c1290S 1) c1290t.values = true := by
  decide +kernel
noncomputable def c1290 : VerifiedNonhalting4 := ⟨c1290M,
  GhostNGram.check_neverHalts c1290M c1290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1290t_closed)⟩
noncomputable def c1291M : Machine 4 := unpackMachine4 22931845487
noncomputable def c1291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33bf0e3338fc23c08cc2f038ff100c4cf10cf00000c00c3c3cf0c02
noncomputable def c1291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3ffff3cfccff3c0fccf3fccf0f3f0ccfceff3b033cccfcf3
noncomputable def c1291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1291tl c1291tr
noncomputable def c1291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1291t⟩
theorem c1291tl_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tl.values = true := by
  decide +kernel
theorem c1291tr_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291tr.values = true := by
  decide +kernel
theorem c1291t_closed : every (GhostNGram.checkLocal c1291M c1291S 1) c1291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1291tl c1291tr (by decide +kernel) c1291tl_closed c1291tr_closed
noncomputable def c1291 : VerifiedNonhalting4 := ⟨c1291M,
  GhostNGram.check_neverHalts c1291M c1291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1291t_closed)⟩
noncomputable def c1292M : Machine 4 := unpackMachine4 22931845527
noncomputable def c1292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc233c4ff130080fc00c4c3c00003c03cf0331
noncomputable def c1292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffcfcf03fccff033cccfccef03bf0eff3b0f3
noncomputable def c1292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1292tl c1292tr
noncomputable def c1292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1292t⟩
theorem c1292tl_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tl.values = true := by
  decide +kernel
theorem c1292tr_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292tr.values = true := by
  decide +kernel
theorem c1292t_closed : every (GhostNGram.checkLocal c1292M c1292S 1) c1292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1292tl c1292tr (by decide +kernel) c1292tl_closed c1292tr_closed
noncomputable def c1292 : VerifiedNonhalting4 := ⟨c1292M,
  GhostNGram.check_neverHalts c1292M c1292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1292t_closed)⟩
noncomputable def c1293M : Machine 4 := unpackMachine4 22931845567
noncomputable def c1293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308ff13008f023cf0031000030030f0cf1
noncomputable def c1293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0f3c0ff33ff33b033f03bf0e033b333
noncomputable def c1293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1293tl c1293tr
noncomputable def c1293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1293t⟩
theorem c1293tl_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tl.values = true := by
  decide +kernel
theorem c1293tr_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293tr.values = true := by
  decide +kernel
theorem c1293t_closed : every (GhostNGram.checkLocal c1293M c1293S 1) c1293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1293tl c1293tr (by decide +kernel) c1293tl_closed c1293tr_closed
noncomputable def c1293 : VerifiedNonhalting4 := ⟨c1293M,
  GhostNGram.check_neverHalts c1293M c1293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1293t_closed)⟩
noncomputable def c1294M : Machine 4 := unpackMachine4 22931845587
noncomputable def c1294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33083c23fc4c023c0803133c433c0000c3c3cf03f1
noncomputable def c1294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc3cf03fccff033ccccccef03bf0ef3380f3
noncomputable def c1294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1294tl c1294tr
noncomputable def c1294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1294t⟩
theorem c1294tl_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tl.values = true := by
  decide +kernel
theorem c1294tr_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294tr.values = true := by
  decide +kernel
theorem c1294t_closed : every (GhostNGram.checkLocal c1294M c1294S 1) c1294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1294tl c1294tr (by decide +kernel) c1294tl_closed c1294tr_closed
noncomputable def c1294 : VerifiedNonhalting4 := ⟨c1294M,
  GhostNGram.check_neverHalts c1294M c1294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1294t_closed)⟩
noncomputable def c1295M : Machine 4 := unpackMachine4 22941493207
noncomputable def c1295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08c023c08cc233c4ff1000030000c40cd
noncomputable def c1295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3fccfcf3fcccf0f3fc3bccec0cf03f
noncomputable def c1295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1295tl c1295tr
noncomputable def c1295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1295t⟩
theorem c1295tl_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tl.values = true := by
  decide +kernel
theorem c1295tr_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295tr.values = true := by
  decide +kernel
theorem c1295t_closed : every (GhostNGram.checkLocal c1295M c1295S 1) c1295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1295tl c1295tr (by decide +kernel) c1295tl_closed c1295tr_closed
noncomputable def c1295 : VerifiedNonhalting4 := ⟨c1295M,
  GhostNGram.check_neverHalts c1295M c1295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1295t_closed)⟩
noncomputable def c1296M : Machine 4 := unpackMachine4 22941573207
noncomputable def c1296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0bc0e3008f023308cf13fc403100003c00cc40fd
noncomputable def c1296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff30ff33f3cff0f3cfcf033f33bfcecccf03f
noncomputable def c1296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1296tl c1296tr
noncomputable def c1296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1296t⟩
theorem c1296tl_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tl.values = true := by
  decide +kernel
theorem c1296tr_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296tr.values = true := by
  decide +kernel
theorem c1296t_closed : every (GhostNGram.checkLocal c1296M c1296S 1) c1296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1296tl c1296tr (by decide +kernel) c1296tl_closed c1296tr_closed
noncomputable def c1296 : VerifiedNonhalting4 := ⟨c1296M,
  GhostNGram.check_neverHalts c1296M c1296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1296t_closed)⟩
noncomputable def c1297M : Machine 4 := unpackMachine4 22947917207
noncomputable def c1297tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31003c7f3003c303f0c03f003fc0000000f000fc000f300
noncomputable def c1297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc008330d3cc3400cd3c0343c0d033c43cf10c034fc0d
noncomputable def c1297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1297tll c1297tlr
noncomputable def c1297trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ccfc3e0ccf8f33e0c0f8f03e0c3080cc20f3083c3e
noncomputable def c1297trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfccc3f0f0fc033f300fc303f00cccc333000fc0c3f
noncomputable def c1297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c1297trl c1297trr
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c1297t⟩
theorem c1297tll_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tll.values = true := by
  decide +kernel
theorem c1297tlr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tlr.values = true := by
  decide +kernel
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1297tll c1297tlr (by decide +kernel) c1297tll_closed c1297tlr_closed
theorem c1297trl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trl.values = true := by
  decide +kernel
theorem c1297trr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trr.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c1297trl c1297trr (by decide +kernel) c1297trl_closed c1297trr_closed
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 22963845327
noncomputable def c1298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f08ff13008f023f30031000030c3330cf1
noncomputable def c1298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3f3c0ff33fc0cf333fcfbcfefffb0f3
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1298t⟩
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tl.values = true := by
  decide +kernel
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298tr.values = true := by
  decide +kernel
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 1) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 22963845367
noncomputable def c1299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3308fc23fc4c023c080310cc4ccc00000c03f30cf1
noncomputable def c1299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffcfcf03fccff033cccfcfe0cfbf3efffb0f3
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1299t⟩
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tl.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299tr.values = true := by
  decide +kernel
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 1) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 22963845387
noncomputable def c1300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3e3f08c3e0308c023c08cc233c403103c4ccc00000cc3f30ff1
noncomputable def c1300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0cfc03fc0ff33fc3cc333cccfffefcfbcfec0cf3f3
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1300t⟩
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tl.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300tr.values = true := by
  decide +kernel
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 1) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 22963845527
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff100c433133c43fc00003c033f0ffc
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0cf03fc3ffcfe3308fc2f0fbffe
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 1) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 22963845567
noncomputable def c1302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc020cc4cf13fc4ffc00003c033f0031
noncomputable def c1302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0cf03fc3fc3fe3f0bc3ef3fbffe
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1302t⟩
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tl.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302tr.values = true := by
  decide +kernel
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 1) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 22963845587
noncomputable def c1303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33083f130080310000cfc0ff0cf1
noncomputable def c1303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03f03ff033f0f8cfe3ff83f3
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1303t⟩
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tl.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303tr.values = true := by
  decide +kernel
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 1) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 22973493207
noncomputable def c1304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbf3e3c08cc23f08ff10f34031000030033c4c02
noncomputable def c1304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff33fc3fccffc3cf3f3fffb033cccf03f
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1304t⟩
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tl.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304tr.values = true := by
  decide +kernel
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 1) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 22973573207
noncomputable def c1305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc23fc43fd300833100003c000c4cf1
noncomputable def c1305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc3fccffcfff033f0fbcfefffb03f
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1305t⟩
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tl.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305tr.values = true := by
  decide +kernel
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 1) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 25475845327
noncomputable def c1306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf38f023308fc20f3003100003000330c02
noncomputable def c1306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff3f3cccf0f333ccff3
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1306t⟩
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tl.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306tr.values = true := by
  decide +kernel
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 1) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 25475845527
noncomputable def c1307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fccf30f3b0333fcccc20cc4c020ff00000f000fc00c4fc2
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1307t⟩
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 1) c1307t.values = true := by
  decide +kernel
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 25479093207
noncomputable def c1308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf38f023308fc203343cd000030000c4c02
noncomputable def c1308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff3f3cccf0f333ccff3
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1308t⟩
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tl.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308tr.values = true := by
  decide +kernel
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 1) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 25479173207
noncomputable def c1309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fccf30f3b0333fcccc20ff4c020cc40000f0003103f4fc2
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1309t⟩
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 1) c1309t.values = true := by
  decide +kernel
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 25491845207
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333308fc20f38c02000030000c4f02
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3fcff3c3cccf3cfcf03f
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 1) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 25495045207
noncomputable def c1311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcff3c0cccf3c0fccc23f08331000003130083ce
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  decide +kernel
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 25507845327
noncomputable def c1312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff8f023308fc23f30031000030c3330c02
noncomputable def c1312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff3f3cccf0f333ccff3
noncomputable def c1312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1312tl c1312tr
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312tl_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tl.values = true := by
  decide +kernel
theorem c1312tr_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312tr.values = true := by
  decide +kernel
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1312tl c1312tr (by decide +kernel) c1312tl_closed c1312tr_closed
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 25507845527
noncomputable def c1313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080310cc43fc00003c033f0ffc
noncomputable def c1313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccf33f083fec0ccff3
noncomputable def c1313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1313tl c1313tr
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1313t⟩
theorem c1313tl_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tl.values = true := by
  decide +kernel
theorem c1313tr_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313tr.values = true := by
  decide +kernel
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1313tl c1313tr (by decide +kernel) c1313tl_closed c1313tr_closed
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 25523845207
noncomputable def c1314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff3fcf03333cf03f3f08c02330803100003c00cc43fe
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1314t⟩
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  decide +kernel
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 25527093207
noncomputable def c1315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0ff8f023308fc20fc43cd000030000c4c02
noncomputable def c1315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1315t⟩
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tl.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tr.values = true := by
  decide +kernel
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 25527173207
noncomputable def c1316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc20ff4c02330833100003c000c43f1
noncomputable def c1316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fccf30ff8ffec0ccff3
noncomputable def c1316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1316tl c1316tr
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1316t⟩
theorem c1316tl_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tl.values = true := by
  decide +kernel
theorem c1316tr_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316tr.values = true := by
  decide +kernel
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1316tl c1316tr (by decide +kernel) c1316tl_closed c1316tr_closed
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 2496653247
noncomputable def c1317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc00d00000cc00c4c02
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1317t⟩
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  decide +kernel
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 2496661247
noncomputable def c1318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc00d00000cc00c4c02
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1318t⟩
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  decide +kernel
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 2496669247
noncomputable def c1319t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff300f3c30f3300cc00f300fcc00020c00800310000000cc000340033
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1319t⟩
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319t.values = true := by
  decide +kernel
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 2496677247
noncomputable def c1320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3400d03343cc000000c0330031
noncomputable def c1320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033ccf300cf03303cc3f3
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1320t⟩
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tl.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320tr.values = true := by
  decide +kernel
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 1) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 2496693247
noncomputable def c1321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc00d00000cc00c4c02
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1321t⟩
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 1) c1321t.values = true := by
  decide +kernel
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
noncomputable def c1322M : Machine 4 := unpackMachine4 2496701247
noncomputable def c1322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc00d00000cc00c4c02
noncomputable def c1322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1322t⟩
theorem c1322t_closed : every (GhostNGram.checkLocal c1322M c1322S 1) c1322t.values = true := by
  decide +kernel
noncomputable def c1322 : VerifiedNonhalting4 := ⟨c1322M,
  GhostNGram.check_neverHalts c1322M c1322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1322t_closed)⟩
noncomputable def c1323M : Machine 4 := unpackMachine4 2496709247
noncomputable def c1323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccf30fcf0330c0803303cc00203343cd00c400003303cc0034c02
noncomputable def c1323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1323t⟩
theorem c1323t_closed : every (GhostNGram.checkLocal c1323M c1323S 1) c1323t.values = true := by
  decide +kernel
noncomputable def c1323 : VerifiedNonhalting4 := ⟨c1323M,
  GhostNGram.check_neverHalts c1323M c1323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1323t_closed)⟩
noncomputable def c1324M : Machine 4 := unpackMachine4 2496717247
noncomputable def c1324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080cd0f34c0200c400d00000cc0f3030d
noncomputable def c1324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3cfccff303cf0f3c0cc333cccccf3
noncomputable def c1324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1324tl c1324tr
noncomputable def c1324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1324t⟩
theorem c1324tl_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tl.values = true := by
  decide +kernel
theorem c1324tr_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324tr.values = true := by
  decide +kernel
theorem c1324t_closed : every (GhostNGram.checkLocal c1324M c1324S 1) c1324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1324tl c1324tr (by decide +kernel) c1324tl_closed c1324tr_closed
noncomputable def c1324 : VerifiedNonhalting4 := ⟨c1324M,
  GhostNGram.check_neverHalts c1324M c1324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1324t_closed)⟩
noncomputable def c1325M : Machine 4 := unpackMachine4 2496733247
noncomputable def c1325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300b03333cc0310000c00033003d
noncomputable def c1325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1325t⟩
theorem c1325t_closed : every (GhostNGram.checkLocal c1325M c1325S 1) c1325t.values = true := by
  decide +kernel
noncomputable def c1325 : VerifiedNonhalting4 := ⟨c1325M,
  GhostNGram.check_neverHalts c1325M c1325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1325t_closed)⟩
noncomputable def c1326M : Machine 4 := unpackMachine4 2496741247
noncomputable def c1326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf3c0cccf30f3cc0230c403d00c400003330ccc0c7c02
noncomputable def c1326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1326t⟩
theorem c1326t_closed : every (GhostNGram.checkLocal c1326M c1326S 1) c1326t.values = true := by
  decide +kernel
noncomputable def c1326 : VerifiedNonhalting4 := ⟨c1326M,
  GhostNGram.check_neverHalts c1326M c1326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1326t_closed)⟩
noncomputable def c1327M : Machine 4 := unpackMachine4 2496749247
noncomputable def c1327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc03d00000cc00c4c02
noncomputable def c1327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1327t⟩
theorem c1327t_closed : every (GhostNGram.checkLocal c1327M c1327S 1) c1327t.values = true := by
  decide +kernel
noncomputable def c1327 : VerifiedNonhalting4 := ⟨c1327M,
  GhostNGram.check_neverHalts c1327M c1327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1327t_closed)⟩
noncomputable def c1328M : Machine 4 := unpackMachine4 2496757247
noncomputable def c1328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3f03330cccf300c403d000000c0330c02
noncomputable def c1328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1328t⟩
theorem c1328t_closed : every (GhostNGram.checkLocal c1328M c1328S 1) c1328t.values = true := by
  decide +kernel
noncomputable def c1328 : VerifiedNonhalting4 := ⟨c1328M,
  GhostNGram.check_neverHalts c1328M c1328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1328t_closed)⟩
noncomputable def c1329M : Machine 4 := unpackMachine4 2496773247
noncomputable def c1329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc70310cc733103330cc00000c0c300031
noncomputable def c1329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f00f0f3f3cfc0cccf33008cc2f30bcf3
noncomputable def c1329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c1329tl c1329tr
noncomputable def c1329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1329t⟩
theorem c1329tl_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tl.values = true := by
  decide +kernel
theorem c1329tr_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329tr.values = true := by
  decide +kernel
theorem c1329t_closed : every (GhostNGram.checkLocal c1329M c1329S 1) c1329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c1329tl c1329tr (by decide +kernel) c1329tl_closed c1329tr_closed
noncomputable def c1329 : VerifiedNonhalting4 := ⟨c1329M,
  GhostNGram.check_neverHalts c1329M c1329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1329t_closed)⟩
noncomputable def c1330M : Machine 4 := unpackMachine4 2496789247
noncomputable def c1330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f03333cc00f00f4c0200000cc00c40c2
noncomputable def c1330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1330t⟩
theorem c1330t_closed : every (GhostNGram.checkLocal c1330M c1330S 1) c1330t.values = true := by
  decide +kernel
noncomputable def c1330 : VerifiedNonhalting4 := ⟨c1330M,
  GhostNGram.check_neverHalts c1330M c1330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1330t_closed)⟩
noncomputable def c1331M : Machine 4 := unpackMachine4 2496797247
noncomputable def c1331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30f3c0f3300b03333cc03d03f43cc00000cc00c43fd
noncomputable def c1331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1331t⟩
theorem c1331t_closed : every (GhostNGram.checkLocal c1331M c1331S 1) c1331t.values = true := by
  decide +kernel
noncomputable def c1331 : VerifiedNonhalting4 := ⟨c1331M,
  GhostNGram.check_neverHalts c1331M c1331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1331t_closed)⟩
noncomputable def c1332M : Machine 4 := unpackMachine4 2503045267
noncomputable def c1332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc0200000cc00c400e
noncomputable def c1332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1332t⟩
theorem c1332t_closed : every (GhostNGram.checkLocal c1332M c1332S 1) c1332t.values = true := by
  decide +kernel
noncomputable def c1332 : VerifiedNonhalting4 := ⟨c1332M,
  GhostNGram.check_neverHalts c1332M c1332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1332t_closed)⟩
noncomputable def c1333M : Machine 4 := unpackMachine4 2515845267
noncomputable def c1333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc0200000cc00c400e
noncomputable def c1333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1333t⟩
theorem c1333t_closed : every (GhostNGram.checkLocal c1333M c1333S 1) c1333t.values = true := by
  decide +kernel
noncomputable def c1333 : VerifiedNonhalting4 := ⟨c1333M,
  GhostNGram.check_neverHalts c1333M c1333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1333t_closed)⟩
noncomputable def c1334M : Machine 4 := unpackMachine4 2535045267
noncomputable def c1334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf3c0cccf30f3fc0230c4c0200c400003330ccc0c403e
noncomputable def c1334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1334t⟩
theorem c1334t_closed : every (GhostNGram.checkLocal c1334M c1334S 1) c1334t.values = true := by
  decide +kernel
noncomputable def c1334 : VerifiedNonhalting4 := ⟨c1334M,
  GhostNGram.check_neverHalts c1334M c1334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1334t_closed)⟩
noncomputable def c1335M : Machine 4 := unpackMachine4 2547845267
noncomputable def c1335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf31fcc70310cc733103330cc00000c0c300031
noncomputable def c1335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f00f0f3f3cfc0cccf3330bcc200fbcf3
noncomputable def c1335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1335tl c1335tr
noncomputable def c1335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1335t⟩
theorem c1335tl_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tl.values = true := by
  decide +kernel
theorem c1335tr_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335tr.values = true := by
  decide +kernel
theorem c1335t_closed : every (GhostNGram.checkLocal c1335M c1335S 1) c1335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1335tl c1335tr (by decide +kernel) c1335tl_closed c1335tr_closed
noncomputable def c1335 : VerifiedNonhalting4 := ⟨c1335M,
  GhostNGram.check_neverHalts c1335M c1335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1335t_closed)⟩
noncomputable def c1336M : Machine 4 := unpackMachine4 2496645327
noncomputable def c1336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf33cf333c3cf3f33c0803130080cc00003000f33033
noncomputable def c1336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1336t⟩
theorem c1336t_closed : every (GhostNGram.checkLocal c1336M c1336S 1) c1336t.values = true := by
  decide +kernel
noncomputable def c1336 : VerifiedNonhalting4 := ⟨c1336M,
  GhostNGram.check_neverHalts c1336M c1336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1336t_closed)⟩
noncomputable def c1337M : Machine 4 := unpackMachine4 2496661427
noncomputable def c1337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf300b03333cc031c0c4c3c0003c0003f0c0d
noncomputable def c1337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1337t⟩
theorem c1337t_closed : every (GhostNGram.checkLocal c1337M c1337S 1) c1337t.values = true := by
  decide +kernel
noncomputable def c1337 : VerifiedNonhalting4 := ⟨c1337M,
  GhostNGram.check_neverHalts c1337M c1337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1337t_closed)⟩
noncomputable def c1338M : Machine 4 := unpackMachine4 2496741427
noncomputable def c1338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c7031f0c40fc0003c0030f30fc
noncomputable def c1338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf3300bc02c0cfcf3
noncomputable def c1338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1338tl c1338tr
noncomputable def c1338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1338t⟩
theorem c1338tl_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tl.values = true := by
  decide +kernel
theorem c1338tr_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338tr.values = true := by
  decide +kernel
theorem c1338t_closed : every (GhostNGram.checkLocal c1338M c1338S 1) c1338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1338tl c1338tr (by decide +kernel) c1338tl_closed c1338tr_closed
noncomputable def c1338 : VerifiedNonhalting4 := ⟨c1338M,
  GhostNGram.check_neverHalts c1338M c1338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1338t_closed)⟩
noncomputable def c1339M : Machine 4 := unpackMachine4 2496653447
noncomputable def c1339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc0c4c31f0c70fc000300003f0031
noncomputable def c1339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf3f00b03333cc3cf
noncomputable def c1339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1339tl c1339tr
noncomputable def c1339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1339t⟩
theorem c1339tl_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tl.values = true := by
  decide +kernel
theorem c1339tr_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339tr.values = true := by
  decide +kernel
theorem c1339t_closed : every (GhostNGram.checkLocal c1339M c1339S 1) c1339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1339tl c1339tr (by decide +kernel) c1339tl_closed c1339tr_closed
noncomputable def c1339 : VerifiedNonhalting4 := ⟨c1339M,
  GhostNGram.check_neverHalts c1339M c1339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1339t_closed)⟩
noncomputable def c1340M : Machine 4 := unpackMachine4 2496661447
noncomputable def c1340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f03333cc3cfc0c4c0d00000fc00c4c02
noncomputable def c1340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1340t⟩
theorem c1340t_closed : every (GhostNGram.checkLocal c1340M c1340S 1) c1340t.values = true := by
  decide +kernel
noncomputable def c1340 : VerifiedNonhalting4 := ⟨c1340M,
  GhostNGram.check_neverHalts c1340M c1340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1340t_closed)⟩
noncomputable def c1341M : Machine 4 := unpackMachine4 2496677447
noncomputable def c1341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc0d00000fc00c4c02
noncomputable def c1341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1341t⟩
theorem c1341t_closed : every (GhostNGram.checkLocal c1341M c1341S 1) c1341t.values = true := by
  decide +kernel
noncomputable def c1341 : VerifiedNonhalting4 := ⟨c1341M,
  GhostNGram.check_neverHalts c1341M c1341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1341t_closed)⟩
noncomputable def c1342M : Machine 4 := unpackMachine4 2496693447
noncomputable def c1342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c703130c40fc000003cc0f30fc
noncomputable def c1342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf3f00b03333cc3cf
noncomputable def c1342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1342tl c1342tr
noncomputable def c1342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1342t⟩
theorem c1342tl_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tl.values = true := by
  decide +kernel
theorem c1342tr_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342tr.values = true := by
  decide +kernel
theorem c1342t_closed : every (GhostNGram.checkLocal c1342M c1342S 1) c1342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1342tl c1342tr (by decide +kernel) c1342tl_closed c1342tr_closed
noncomputable def c1342 : VerifiedNonhalting4 := ⟨c1342M,
  GhostNGram.check_neverHalts c1342M c1342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1342t_closed)⟩
noncomputable def c1343M : Machine 4 := unpackMachine4 2496701447
noncomputable def c1343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300b03333cc00d00000fc00c4c0d
noncomputable def c1343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1343t⟩
theorem c1343t_closed : every (GhostNGram.checkLocal c1343M c1343S 1) c1343t.values = true := by
  decide +kernel
noncomputable def c1343 : VerifiedNonhalting4 := ⟨c1343M,
  GhostNGram.check_neverHalts c1343M c1343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1343t_closed)⟩
noncomputable def c1344M : Machine 4 := unpackMachine4 2496717447
noncomputable def c1344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc0cccf3003cc0d00000fc00c4c02
noncomputable def c1344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1344t⟩
theorem c1344t_closed : every (GhostNGram.checkLocal c1344M c1344S 1) c1344t.values = true := by
  decide +kernel
noncomputable def c1344 : VerifiedNonhalting4 := ⟨c1344M,
  GhostNGram.check_neverHalts c1344M c1344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1344t_closed)⟩
noncomputable def c1345M : Machine 4 := unpackMachine4 2496733447
noncomputable def c1345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300b03333cc0310003c0003f0c3d
noncomputable def c1345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1345t⟩
theorem c1345t_closed : every (GhostNGram.checkLocal c1345M c1345S 1) c1345t.values = true := by
  decide +kernel
noncomputable def c1345 : VerifiedNonhalting4 := ⟨c1345M,
  GhostNGram.check_neverHalts c1345M c1345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1345t_closed)⟩
noncomputable def c1346M : Machine 4 := unpackMachine4 2496741447
noncomputable def c1346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf3c0cccf30f3cc02f0c4c3d00c400003f30fcc0c7c02
noncomputable def c1346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1346t⟩
theorem c1346t_closed : every (GhostNGram.checkLocal c1346M c1346S 1) c1346t.values = true := by
  decide +kernel
noncomputable def c1346 : VerifiedNonhalting4 := ⟨c1346M,
  GhostNGram.check_neverHalts c1346M c1346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1346t_closed)⟩
noncomputable def c1347M : Machine 4 := unpackMachine4 2496749447
noncomputable def c1347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff3cf03333cc3cf300b03130f70fc00000fc00c7c02
noncomputable def c1347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1347t⟩
theorem c1347t_closed : every (GhostNGram.checkLocal c1347M c1347S 1) c1347t.values = true := by
  decide +kernel
noncomputable def c1347 : VerifiedNonhalting4 := ⟨c1347M,
  GhostNGram.check_neverHalts c1347M c1347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1347t_closed)⟩
noncomputable def c1348M : Machine 4 := unpackMachine4 2496757447
noncomputable def c1348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008c3130f4c02c3f0031000303c03f3031
noncomputable def c1348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff0cccf3f3cfccf
noncomputable def c1348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1348tl c1348tr
noncomputable def c1348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1348t⟩
theorem c1348tl_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tl.values = true := by
  decide +kernel
theorem c1348tr_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348tr.values = true := by
  decide +kernel
theorem c1348t_closed : every (GhostNGram.checkLocal c1348M c1348S 1) c1348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1348tl c1348tr (by decide +kernel) c1348tl_closed c1348tr_closed
noncomputable def c1348 : VerifiedNonhalting4 := ⟨c1348M,
  GhostNGram.check_neverHalts c1348M c1348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1348t_closed)⟩
noncomputable def c1349M : Machine 4 := unpackMachine4 2496773447
noncomputable def c1349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc3d00000fc00c4c02
noncomputable def c1349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1349t⟩
theorem c1349t_closed : every (GhostNGram.checkLocal c1349M c1349S 1) c1349t.values = true := by
  decide +kernel
noncomputable def c1349 : VerifiedNonhalting4 := ⟨c1349M,
  GhostNGram.check_neverHalts c1349M c1349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1349t_closed)⟩
noncomputable def c1350M : Machine 4 := unpackMachine4 2496797447
noncomputable def c1350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c0c4c3130f70fc000003c03f0031
noncomputable def c1350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfc0cccf3f3cf0cf
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1350t⟩
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tl.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350tr.values = true := by
  decide +kernel
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 1) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 2503045467
noncomputable def c1351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f03333cc3cfc0c4c0200000fc00c4c0e
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1351t⟩
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 1) c1351t.values = true := by
  decide +kernel
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 2535045467
noncomputable def c1352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf3c0cccf30f3fc02f0c4c0200c400003f30fcc0c4c3e
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1352t⟩
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  decide +kernel
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 2496645527
noncomputable def c1353tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc30f03c3c0c00f3c0c00000300003030003c0
noncomputable def c1353tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f313ccc7f33103cc43331000c4c031f00c73331
noncomputable def c1353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c1353tll c1353tlr
noncomputable def c1353trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3c2fc30833c23cf0b30023fcc7ff310c008f0c2
noncomputable def c1353trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3c03cf30f3cc0cf0c3cf30f3f003fc0cf
noncomputable def c1353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1353trl c1353trr
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c1353t⟩
theorem c1353tll_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tll.values = true := by
  decide +kernel
theorem c1353tlr_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tlr.values = true := by
  decide +kernel
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c1353tll c1353tlr (by decide +kernel) c1353tll_closed c1353tlr_closed
theorem c1353trl_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353trl.values = true := by
  decide +kernel
theorem c1353trr_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353trr.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1353trl c1353trr (by decide +kernel) c1353trl_closed c1353trr_closed
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 2515845547
noncomputable def c1354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080f10fc4c0203f03fc000003c0cf0031
noncomputable def c1354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf3cfccff3c0cf3333c38cce3f3b0f3
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1354t⟩
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tl.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tr.values = true := by
  decide +kernel
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 2547845547
noncomputable def c1355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf30f3ccfe3ffb03300c43f100000fc0ff0c02
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1355t⟩
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  decide +kernel
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 3776653227
noncomputable def c1356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc0cd000000c00c4c02
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1356t⟩
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 1) c1356t.values = true := by
  decide +kernel
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 3776653247
noncomputable def c1357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc0cd000000c00c4c02
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1357t⟩
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  decide +kernel
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 3776653267
noncomputable def c1358t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff300f3c30f3300cc00f300fcc00020c008003100000000c003340033
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1358t⟩
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358t.values = true := by
  decide +kernel
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 3776653287
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3400d03343cc000000c0330031
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033ccf300cf03303cc3f3
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 3776653327
noncomputable def c1360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc0cd000000c00c4c02
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1360t⟩
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 1) c1360t.values = true := by
  decide +kernel
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 3776653347
noncomputable def c1361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc0cd000000c00c4c02
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1361t⟩
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  decide +kernel
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 3776653367
noncomputable def c1362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccf30fcf0330c0803303cc00203343cd0f3000000300cc00c4c02
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1362t⟩
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  decide +kernel
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 3776653387
noncomputable def c1363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c080cd0f34c0203303cc000000c0c30031
noncomputable def c1363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c3f3cfccff303cf0f3c0cc333cccccf3
noncomputable def c1363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1363tl c1363tr
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1363t⟩
theorem c1363tl_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tl.values = true := by
  decide +kernel
theorem c1363tr_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363tr.values = true := by
  decide +kernel
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1363tl c1363tr (by decide +kernel) c1363tl_closed c1363tr_closed
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 3776653427
noncomputable def c1364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc02c0cccf300c400d0000c0000f00cd
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1364t⟩
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 1) c1364t.values = true := by
  decide +kernel
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 3776653447
noncomputable def c1365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf3c0cccf30f3cc0203370cdc0c400000f003130c7c02
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1365t⟩
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 1) c1365t.values = true := by
  decide +kernel
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 3776653467
noncomputable def c1366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc0cd000003c00c4c02
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1366t⟩
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  decide +kernel
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 3776653487
noncomputable def c1367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3f03330cccf300340cd000003c00c4c02
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1367t⟩
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  decide +kernel
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 3776653527
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f310334331ccc4f3100f003100000c0c303031
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f00f0f3f3cfc0cccf33008cc2f30bcf3
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 3776653567
noncomputable def c1369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f03333cc00f0334c02000003c00c40c2
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1369t⟩
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  decide +kernel
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 3776653587
noncomputable def c1370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30f3c0f3300b03333cc03103340fc000003c0ff03cd
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  decide +kernel
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 3776661207
noncomputable def c1371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc0cd00000310034c02
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  decide +kernel
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 3779869207
noncomputable def c1372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc020000031033400e
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  decide +kernel
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 3795869207
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc020000031033400e
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 3811869207
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf00fcc0ff3003cc0033300cc30f30c00800cd00008003100000300000034003e
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 2) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 3827869207
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3373313cc7f3100c703100000c0c300331
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f00f0f3f3cfc0cccf3330bcc200fbcf3
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 3776677207
noncomputable def c1376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccf3003cc0200000310337033
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  decide +kernel
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 3776693207
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf33cf333c3cf3f33c083cd300803100003000337033
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 3776701207
noncomputable def c1378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3ccf3330b033c03f331033703100000310cc4c02
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1378t⟩
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  decide +kernel
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 3776733227
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30c7c3103f403100030003033031
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf3f00b03333cc3cf
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 3776733247
noncomputable def c1380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f03333cc3cfc0c40fd0000c0c00c4c02
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1380t⟩
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  decide +kernel
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 3776733287
noncomputable def c1381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333cc0fd0000c0c00c4c02
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  decide +kernel
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 3776733327
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300b03333cc031000000c30300fd
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 3776733387
noncomputable def c1383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc0cccf3003c0fd0000c0c00c4c02
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1383t⟩
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  decide +kernel
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 3776733447
noncomputable def c1384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf3c0cccf30f3cc0203f70fdc0c400030f0031f0c7c02
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1384t⟩
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  decide +kernel
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 3776733467
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff3cf03333cc3cf30080fdc3f40310000c3cc0c7c02
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 3776733487
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf333c3cff0ccc02c0cccf3c0f703100f4c3c0000c0000c40fd
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 3776733527
noncomputable def c1387tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcc3f0fc0ff00c3cf3003c00000c0033033c0
noncomputable def c1387tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf73313cc7f3100c70310ff33fc3ff0331
noncomputable def c1387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1387tll c1387tlr
noncomputable def c1387trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc2f3083fdcff4c02fcf40fd0cf733d3cf70fd
noncomputable def c1387trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff3cf00fff0b03333cf0cf
noncomputable def c1387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1387trl c1387trr
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1387t⟩
theorem c1387tll_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tll.values = true := by
  decide +kernel
theorem c1387tlr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tlr.values = true := by
  decide +kernel
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1387tll c1387tlr (by decide +kernel) c1387tll_closed c1387tlr_closed
theorem c1387trl_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387trl.values = true := by
  decide +kernel
theorem c1387trr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387trr.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1387trl c1387trr (by decide +kernel) c1387trl_closed c1387trr_closed
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 3776741207
noncomputable def c1388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf3c0cccf30f3cc0203f70fdf0c400000c703130f7c02
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1388t⟩
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  decide +kernel
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 3779949207
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02f0c40fdc3f7031000300000c4c31
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf3303b03333cc3cf
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 3811949207
noncomputable def c1390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02f0f40fdc3f70310003c0000c4c3d
noncomputable def c1390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf330fb03333cc3cf
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1390t⟩
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tl.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tr.values = true := by
  decide +kernel
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 3776757207
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3ccf3303c3cf03f4c020000031c0c7033
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 3776773207
noncomputable def c1392tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc7c3c0000c7003100f0303c000000c0c0f0300c3c0
noncomputable def c1392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff31f3cc43f31cfcc70f313ccc7f33103cc4cf31
noncomputable def c1392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c1392tll c1392tlr
noncomputable def c1392trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf0833c2ccf08f3c20c008f0c2c00f400fdc03f7f0c2
noncomputable def c1392trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cf00f3f03cf30f3cc0cf0c3cf30f3f003fc0cf
noncomputable def c1392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1392trl c1392trr
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1392t⟩
theorem c1392tll_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tll.values = true := by
  decide +kernel
theorem c1392tlr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tlr.values = true := by
  decide +kernel
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c1392tll c1392tlr (by decide +kernel) c1392tll_closed c1392tlr_closed
theorem c1392trl_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392trl.values = true := by
  decide +kernel
theorem c1392trr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392trr.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1392trl c1392trr (by decide +kernel) c1392trl_closed c1392trr_closed
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 2) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 3776789207
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cfc0cccf3003cc02030803d000003103f43c2
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 5059845247
noncomputable def c1394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc02000000c00c40ce
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1394t⟩
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  decide +kernel
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 5059845327
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc02000000c00c40ce
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 5059845447
noncomputable def c1396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf3c0cccf30f3c0ce300bc02c0c400000f003130c70ce
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1396t⟩
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  decide +kernel
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 5059845527
noncomputable def c1397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c40fc0ff00310f033c000000c0c30003c
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc2330bcc23f08002ccc4f31fcc4c02
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c1397tll c1397tlr
noncomputable def c1397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3cf38033033b0ce0f3b033
noncomputable def c1397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f00fcfccff3ffcf0cf
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tll.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tlr.values = true := by
  decide +kernel
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trl.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397trr.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 5063053207
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc02000003100340ce
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 5063093207
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc02000003100340ce
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 5063133207
noncomputable def c1400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf033b03333cc03d0000c0000c4c02
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1400t⟩
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  decide +kernel
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 5063173207
noncomputable def c1401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73310f033c000000c0c300031
noncomputable def c1401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc2330bcc23f0800200f40fd0ff4c02
noncomputable def c1401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1401tll c1401tlr
noncomputable def c1401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3cf38033033b0ce0f3b033
noncomputable def c1401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3f00fcfccff3ffcf0cf
noncomputable def c1401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1401trl c1401trr
noncomputable def c1401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1401tl c1401tr
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1401t⟩
theorem c1401tll_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tll.values = true := by
  decide +kernel
theorem c1401tlr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tlr.values = true := by
  decide +kernel
theorem c1401tl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1401tll c1401tlr (by decide +kernel) c1401tll_closed c1401tlr_closed
theorem c1401trl_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trl.values = true := by
  decide +kernel
theorem c1401trr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401trr.values = true := by
  decide +kernel
theorem c1401tr_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1401trl c1401trr (by decide +kernel) c1401trl_closed c1401trr_closed
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1401tl c1401tr (by decide +kernel) c1401tl_closed c1401tr_closed
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 5075845207
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf33cf333c3cf3f30f38f0203380310000300300b033
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 5091845227
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0230c7c31300803100030003033031
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf3c3fb03333cc3cf
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 5091845247
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f03333cc3cfc0c4c020000c0c00c40fe
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 5091845287
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc020000c0c00c40fe
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 5091845327
noncomputable def c1406t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03fb03333cc031000000c3030c02
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1406t⟩
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  decide +kernel
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 5091845387
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c03cf00fcc00f30c3cc0ff3000cc3002003f8003100000300c00008c033
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 2) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 5091845447
noncomputable def c1408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf3c0cccf30f3c0fe300bc02c0c400030f0031f0c70fe
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1408t⟩
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  decide +kernel
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 5091845467
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff3cf03333cc3cf03f8c02f0080310000c3cc0c70fe
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 5091845567
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f03333ccc020000c3c00c40fe
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 5095053207
noncomputable def c1411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f0c4c0d300b031000300000c4c31
noncomputable def c1411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fcf3c3fb03333cc3cf
noncomputable def c1411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1411tl c1411tr
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1411t⟩
theorem c1411tl_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tl.values = true := by
  decide +kernel
theorem c1411tr_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411tr.values = true := by
  decide +kernel
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1411tl c1411tr (by decide +kernel) c1411tl_closed c1411tr_closed
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 5095133207
noncomputable def c1412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf03fb03333ccc3d0003c0000c4c02
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  decide +kernel
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 5107909207
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa04e55a805726bdcd6016600655a8aab0000ca600019d30c08002800050a001c0027358002833a9a900009ce8a04000773a615015400675600000000100000004e74e0002d7b9d3800000008a066ab0000302
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550009b672cd404d7b6cb350000b67000ddcea2cc0028009aab01669af6aac002d7b574f9aac0026a6c0006a35483000004d5c5c00055294830154000120c000252948300011aa520c0006751a9b
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1469684122755) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x26bdee755ee409c8019d46a04d73a8c6a9aa5294a40048000), (unpackWindows 6 3 5 0x26ab00b32cd402a80028000), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 2) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1469684122755) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
