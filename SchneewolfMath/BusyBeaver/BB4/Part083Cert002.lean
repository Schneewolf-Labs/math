import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c233M : Machine 4 := unpackMachine4 21827119447
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f0fc8fcd03c83c33c340f130343fc00000fc00c4ccd
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 23107119447
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f03c83c300c400003f0c0d
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 67135447
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c330f40f203f0000f000031
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 86343447
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff133c7c31fcc7cf10ff3f3c03f033c00003003cf0031
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383c30f38ccef338fcefff7cfd3ff7f3df0f4f3d33f40f2
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 89543447
noncomputable def c237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f4ff133c7cf1ffc7c310cc43fc00000fc00c7f31
noncomputable def c237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0f0c3ce333bcce3f38ffdfff4cfd3cf7f3df3f40f2
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c237t⟩
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  decide +kernel
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 92743447
noncomputable def c238tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3100c4c31f0c40fc000003c0cf03fc
noncomputable def c238tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0f4f3dfcf7ff133c7cf13fc4c3d
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c238tll c238tlr
noncomputable def c238trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e0038c0ef0383323ff7ffd00c80f2
noncomputable def c238trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030fccefc380ce33383ce
noncomputable def c238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c238trl c238trr
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c238t⟩
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tll.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tlr.values = true := by
  decide +kernel
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238trl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trl.values = true := by
  decide +kernel
theorem c238trr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238trr.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c238trl c238trr (by decide +kernel) c238trl_closed c238trr_closed
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 118343447
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333fbcfef3f7c3d33f40f2f0c7ffc00c43fc00000fc3ff0c3d
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 121543447
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333fbcfefff43fd3ff40f233f4c3df0f403100000fcf0c7cfd
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 124743447
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f403100000fc0ff3c31
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff8ffefff8cfefff40f20fcbcfe
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 2627151447
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032cc0c8303dc00f4c03dcc0f40031c00c700fc0000000fc303f0003d
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfcc33f00cfccf0c00cf3033f03c330f0cc0f2003cb00f200f0c33c3
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 2) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 2) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 5187151447
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc3203cb0f200c703100000fcc3f0c3d
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033cccf0f3c00f0f0f3c33f0f00f
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 9027151447
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf032003c8033d03cf43f3d000c40f310000000fc033f0303d
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf0ff3c03c30c33c03cf3cfc83ff2033c83cf20cfc8fff2
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 11587151447
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c8f3320fcf43c3d0ccf4f032030c40cfc000c40f00000000300003f0303d
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c30cf00c3c0f0f0f33cfff20300cfcf2003c8f0f23cfc803c3
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 15427151447
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0f20f0ccff30f7c3d00000fc00c7c32
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 70359447
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c4303d0c0c40031c00c73031c03f0c03c003f0003c00003c000c00f0c0fc
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0f33c3c0f0cf00300f0cc3c30c33b00ce30338c0f2003cb00f20033b30ce
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 73559447
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0f4c03d0c0f4003dcc0c4f031c00f70031303f00031003f0000030003c000c03f03031
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c330f0c33c300f0f30033c00f03c3cc338c0ce0c33800cec03c8c0f2c03383003
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 76759447
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c80032c00c8303d0c0c4f031cc0f40031c03f0c0fcc00f00000f0000003c003f30031
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0cc3c30cf0c03c3c030cc0c3c0f0cf0030c33b30ce00338c0f200038c00ec033800c3
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 2) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 2) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 86359447
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c3c000cf3c33c03c03cf0000003c000f3000ff00
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f13f0c4ff310c3c4f031033f3ccfc000c40c31
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246012) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ce0fcf73f3d003c83c3dcf3c4303dcc0f73c3d
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c33f00cff0300f0fc3ce0f33b3cce00f38f003
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 5 3 2 0xfcc3f00), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246012) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 89559447
noncomputable def c251tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22817f2600016250fe6f709fc43f8bdc27f335e2f709fccd79bdc27f10fe00029fc43f805c27f00040045c9c0000000040335600001000011fb7f27335e01709fc
noncomputable def c251tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x102fd9f9400443f67e5af26bdef705fc9ef7bdc1af27bdef705fc9817bdc1af2605ef705fc9800bdc100010fdbe8519a8002fb1af26002f705fc9af7bdc1
noncomputable def c251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37715192469) c251tll c251tlr
noncomputable def c251trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x335e017b84e43f8bdee1390fe000b84e0010b87ecf80046e1fb3e43f805ee13808cc3f6afd00000114e08087ef70ff1021ebdc3fc519aaf70ff1466bbdc3fc40007edf382
noncomputable def c251trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x21fb87f96d19aee1fe5b021e017f96c087ae1fe5b466ab87f96c00008a740300016f9d00c08c805fb5643f9bdee13b35e6f7b84e0233b87ed5919a800060b
noncomputable def c251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3529976035406) c251trl c251trr
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36374515697) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1fb7f70fae1f00bfbded7bd817b87edbdc17b80170001601140010000), (unpackWindows 7 3 5 0x19af10fe0119466a043c0040000), c251t⟩
theorem c251tll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tll.values = true := by
  decide +kernel
theorem c251tlr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlr.values = true := by
  decide +kernel
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37715192469) c251tll c251tlr (by decide +kernel) c251tll_closed c251tlr_closed
theorem c251trl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trl.values = true := by
  decide +kernel
theorem c251trr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trr.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3529976035406) c251trl c251trr (by decide +kernel) c251trl_closed c251trr_closed
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36374515697) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 92759447
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x89c2b5ab102275ad6ac40898af0ab102260009e551378002ba902277856ac400442ac9e400115ab2790004004599c000000004026f50000100001178327900000002281
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1566500d137800050b00115ad593800008a74030001066500c0040af064e0011785593800056acca20001783328800042acca20226015e0f800442b564e
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15eb5ac2b5bc2a2bc2b5642acbc1801140010000), (unpackWindows 4 3 5 0x22689bc0040000), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 102359447
noncomputable def c253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3fbc0303f8c3d03c8cfe30c40fc00c4c3c0003000f0f3c31
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c253t⟩
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  decide +kernel
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 105559447
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00c3c333f80f203fbcfe30f4c31f0c40fc000300000c7c3d
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 67175447
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3c83c300c400003f0c3d
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 67183447
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f20f0cffd33f43fd03c83f130f43fc00000fc00c40fd
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 5187199447
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf000c3c3003cc3d00000fc00c40f2
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 7747199447
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cf40f20f0c031000030003f0c3d
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 9027199447
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3cf40f20f0c33100000fc00c4c3d
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 11587199447
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3033cf3d03c830300c433100000c003f0c3d
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 15427199447
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c83c300c400003f0c3d
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 20547199447
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03c8cfd3ff43c330f40310cc40fc00003c00ff0f3d
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 21827199447
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f23ff40f20f0c3f130f43fc00000fc00c4cfd
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 23107199447
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff03c83f20f0cc3d33f43fc00000fc00c4ffd
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 24387199447
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03c83c300c400003f0c3d
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 7750247467
noncomputable def c266tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f00cf0030300ccc000c00c30000000c000330000f00
noncomputable def c266tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c400310c0c40c3103cf000fc000f00c3c00cf00cfc
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53184) c266tll c266tlr
noncomputable def c266trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc830f20f3c833f20ccc83f320fcc430320f0c800f2
noncomputable def c266trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c00cf0333c03cf003380cce0f038330e0fc3803c3
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c266t⟩
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tll.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlr.values = true := by
  decide +kernel
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53184) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trl.values = true := by
  decide +kernel
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trr.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 9030247467
noncomputable def c267tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30c00003000cc033c0
noncomputable def c267tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3130c4331ccc4031c3f03fccff3031
noncomputable def c267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c267tll c267tlr
noncomputable def c267trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce3038f0e0338cf23cc80f2c3c8ff2
noncomputable def c267trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3cfc33f383c3cf0c0cf
noncomputable def c267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c267trl c267trr
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c267t⟩
theorem c267tll_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tll.values = true := by
  decide +kernel
theorem c267tlr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tlr.values = true := by
  decide +kernel
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c267tll c267tlr (by decide +kernel) c267tll_closed c267tlr_closed
theorem c267trl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267trl.values = true := by
  decide +kernel
theorem c267trr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267trr.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c267trl c267trr (by decide +kernel) c267trl_closed c267trr_closed
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 20550247467
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303103cc40cfc03cf000fc000c40fc033f0003c000000c00030f00003c
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0fff003380cce00f0c3ff20c0380cf20c0c800f20cfc83f0e
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 21830247467
noncomputable def c269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff30fc0ff303c000300000f00fc
noncomputable def c269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c8c3203cb3f1c0c4c310fc4ff1
noncomputable def c269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c269tll c269tlr
noncomputable def c269trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3b0ce3338c0e0fcb3f23fc80ce
noncomputable def c269trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffcfc33f383c3cf0c0ff
noncomputable def c269tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c269trl c269trr
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c269t⟩
theorem c269tll_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tll.values = true := by
  decide +kernel
theorem c269tlr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tlr.values = true := by
  decide +kernel
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c269tll c269tlr (by decide +kernel) c269tll_closed c269tlr_closed
theorem c269trl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trl.values = true := by
  decide +kernel
theorem c269trr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269trr.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c269trl c269trr (by decide +kernel) c269trl_closed c269trr_closed
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 1353447467
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33c8c0e0f0f03100000fc00c40f2
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 5193447467
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf000c3c3003c0f233c803100000fcc0c4c0e
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 7753447467
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc40c31330c4cf31033f00031000000f00003f0c031
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c3f0e00f0c03cf0ffc8300e003c830f20f3c83c0e
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 9033447467
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc40f3130fc400310000000fc033f0c031
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c03c300f3c300e0c3c80cf20ffc83f0e
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 10313447467
noncomputable def c274t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf00f0c03cf0c03833f20ffc80cc3003c8c03103cc800fc000000f3c000c430f2
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c274t⟩
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  decide +kernel
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 11593447467
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc4c03103cc4c3f1003f00cfc0000003c003f000031
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf03c0c03c300f3c300e0c3c80cf20ffc83f0e
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 14153447467
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff03bcf230383c303c8031c0c4cfc00000fcf3f0cf2
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 20553447467
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1300c40f3130fc40cfc000000fc0003f00031
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc03c300ffc300e0c3c80cf20ffc83f0e
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 9036647467
noncomputable def c278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43310ff33fc00c733c03f303c000003c0cf30fc
noncomputable def c278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf20fc8f3203cb0f230c83323cc4032c0cb332
noncomputable def c278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c278tll c278tlr
noncomputable def c278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0f38f0e033b0ce303830e3fc800ec03b30e
noncomputable def c278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3cfc3033f0cf330c3c33f380c3c30f3c3
noncomputable def c278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c278trl c278trr
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c278t⟩
theorem c278tll_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tll.values = true := by
  decide +kernel
theorem c278tlr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tlr.values = true := by
  decide +kernel
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c278tll c278tlr (by decide +kernel) c278tll_closed c278tlr_closed
theorem c278trl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trl.values = true := by
  decide +kernel
theorem c278trr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278trr.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c278trl c278trr (by decide +kernel) c278trl_closed c278trr_closed
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 21836647467
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc73fc00c703103f30fc000003cc0f03fc
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c3c8cf20fc8c323fc4032c0c80f2
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce33383cecf380ce003b00e303b0ce
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c3c30ccc30f0cfc3
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 7759847467
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x11170002ba9445d79e2ea62e562f3c3000000008a040004d942810010ca162700005e6ca20000000004022e50000100001001162722e50af3c30
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x462f3647445d79b154c00050a7403445c000142c0040af36470222015e6e8088cf179ba0000ca14e08088800271602233651c5800008a7403
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x179e278b80579b298bcc579de6c650a01140010000), (unpackWindows 4 3 5 0x22288b80040000), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 2) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 2) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 9039847467
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0f0003c0000300030033c
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8f3203cb0f2ccc4f31c0c4c310cc4c32
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f003cc0f0c3c338cce3038f0e0338fce
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c30f3f0c00fc03f30f
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 14159847467
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cb03103cb0f233f3cfc00000fcc3f0031
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcf0cfc3f03b0030f0ffc3
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 21839847467
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2c3c8cf23fc43f1cfc40f2c0c73fc00c70fc00000fc0ff0cf1
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffc0ff3c33f0c0ffc00f3ce3f38cce3fc8c0e0f383c3
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 18006247467
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0f33cfccf0033c00003c000000f0333c
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038f0f2fc3c800f23c0c7f0310c0c830f2
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c284tll c284tlr
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffc33ff3cffff0ff0c3fcf0ff00ffff03f0c0fcf03ffc00cf0cefc338f00300f0c00ff
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 89455467
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e00c400003f000d
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 89463467
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e00c400003f000d
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 89479467
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0e000c00d00000fc00c40f2
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 89495467
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e00c400003f000d
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 89503467
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e00c400003f000d
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 89519467
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0e000c00d00000fc00c40f2
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 89535467
noncomputable def c291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f230380310000c0003f003d
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c291t⟩
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  decide +kernel
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 89543467
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3383c303c8c0e3c383313cc403100000fc30c403d
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 89559467
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc403130c70c00003000cc000fc
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc033c0cf0e00f40f230380ce
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 89575467
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0f23038f0e00c433100000c003f003d
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 89583467
noncomputable def c295t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f383c33c383f23038cce0cf40f100f43fc00000fc00c40f2
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c295t⟩
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  decide +kernel
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 89591467
noncomputable def c296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c0e00c400003f003d
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c296t⟩
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  decide +kernel
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 2655847467
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30383c300c400003f00f2
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 15455847467
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c03f0338c0e3c383033cc4c310cc40fc00000c000c40f2
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 102303467
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330340f230f80310003c0003f000d
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 102335467
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f230f80310003c0003f0c3d
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 102375467
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f230f80310003c0003f0c3d
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 102383467
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1157ddb78b47c6776de2d115781578b47c66055e2d271981578b4001176e6a71f19800052800000000401157800050800100116a727198000528
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x455f76ddb1515781576c57c66055db1671981576c5022a002aef408aaaedbbd00000008a040002aedca10000dbb728408ab6edbbd
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2687002966196) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x45382000176e4e0a338b6edbcd0010055db540045db76d5abe2abb6f36338aaedbcd9c6776ddb16af8800abcd8ce2002af36af8b6edbcd
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdc9d00c08aaaed7e6022adbb5f9800008a74038ce2abb677aaf8b6ed9deabe2002a77a338800a9deabe2abb677a338b6ed9de
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37178320790) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137247151813) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5db9bb6e055db76aaed001401140010000), (unpackWindows 8 3 5 0x22b38cdf19c671abe28abc0040000), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2687002966196) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37178320790) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137247151813) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 105455467
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f83c303f80f230f8cfe3034c31f0c40fc000300000c7c0d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 105503467
noncomputable def c304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0f0fc0d03c8c3ef0c400d00000fc00c4c0d
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  decide +kernel
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 105511467
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c8c3e33fbc3100000fc00c7c0d
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 105535467
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f83c303c8c3e33fbc3130f40fc0003c0000c7c3d
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 105543467
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3e33fbcfef0c7c3d00000fc00c40f2
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 105559467
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3fbc0303f80f230f8cfe30f4c31f0c40fc000300000c7c3d
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 105575467
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfe0f0fc3e03c8c3e33f8031f0c4cfc00000fcf3f3c3d
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 105583467
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f403100000fc0ff3c31
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfe3ff83f23ff7ffd03c8c3e
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 105591467
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c8c3e33fbc3100000fc00c7c3d
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 7788647467
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c8ff203cbc32fcc8cf20ff3f3c03f033c00003003cf0031
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c3c3333c3cf3ff8cfef3f8f3e30fbc3efcfbffe
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 20588647467
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff0f0ccff33f8c3ef0fbcfef0cbffc00c43fc00000fc3ff00f2
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 7791847467
noncomputable def c314tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x20284e3551544a0a185e3855129e86178e0000839a1551c0000000000801544a000002000002000855470000086139a20
noncomputable def c314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xe6851c08855186179d290000000851c08000084e685010085400925d90021585e497640000000021404855100009d29
noncomputable def c314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 36407840084) c314tll c314tlr
noncomputable def c314trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2147200c85570000a14a2155e185e852802150027594600856139a4458020d0028613a0083617a184e8021585e75946
noncomputable def c314trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x21566185e49dc855186138a6b21564000249dc021500284e5f215440000282c00080a184e3700021e86138dc021585e84e5f
noncomputable def c314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1750190083) c314trl c314trr
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2289217605910) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x1e8610a18617a100286185e84e6a184e39a140085000080000), (unpackWindows 4 3 6 0x8548551000200000), c314t⟩
theorem c314tll_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tll.values = true := by
  decide +kernel
theorem c314tlr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tlr.values = true := by
  decide +kernel
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 36407840084) c314tll c314tlr (by decide +kernel) c314tll_closed c314tlr_closed
theorem c314trl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314trl.values = true := by
  decide +kernel
theorem c314trr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314trr.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1750190083) c314trl c314trr (by decide +kernel) c314trl_closed c314trr_closed
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2289217605910) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 15471847467
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f0f0cc3ff3f80fe33fbc0303c8c31f0c40fc000300000c4c3e
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 20591847467
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c4c31f0c4cfc000300003f3cfc
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3c330ffcfef0f80fe33fbc03
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 118247467
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f83c300c400003f00f2
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 121463467
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f230f800d00000fc00c40cd
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 121471467
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf343f1033403100000fc0ff00f1
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe3ff80fe0fc803e30f8cfe
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 121495467
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c8c3e3cf8031000030003f00cd
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 121503467
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c303c8c3e3cf833100000fc00c40cd
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 121519467
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030f0c0f230f8f3e00c433100000c003f00cd
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 121543467
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d03f7c3100000fc00c4c3d
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfef3f80f20ff4ffdfff4c3e
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 121551467
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c3e00c400003f00fd
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 121575467
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83c33cf80f230f8cfe03f40310cc40fc00003c00ff03fd
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 121583467
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cc3e03c83f233f83f103f43fc00000fc00c43fd
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 121591467
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83c30fc8c3e33f80fd0ff43fc00000fc00c40f2
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 121599467
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c303c8c3e00c400003f00fd
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 124647467
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83c303f8cfe0ff80f20fc83fc00000fc00c4c3e
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 1366247487
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f0338f3103c83c300c70c003f03000003000cc00c31
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 1369447487
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f0338f3103c83c330c40fc00c73000003000c300331
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 1398247487
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c40cfc000c4c3c000000c00000f0000fc
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c03c30c03c00fe0fcc400f2033c80cfe
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 1401447487
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c80f2c3cb3f130c43f13fc40310ff33fc03f0000c00303cc3f3031
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cf303f3c33f0cccf300c3fecff80fecfc8ff2c3f83c3
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 2627063487
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f0f3c0f233c83c3c0c400d00000fc00c40cd
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 2627079487
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f0f3ccf20f0c00fc0c40cd00000fc00c40f2
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 2627095487
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc0370f1c0c7331cfc40fc0ff03000000c003c00031
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3cf0f0f0cc0f333c0f233c83cd03370cdcf34ff2
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 2627103487
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcd03334c3f1303c4ccf133fc4c03100cc40cfc0000000fc000c40f31
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf0c03c330f0fc3c33f20ffc830f203f3400f2033c803c3
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 2627119487
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x334c3f133fc4c0f100cc40f31333c40031003f00cfc00f000000003000cc003f00c031
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf0fc3c03cf0c03c0f0300f0c330f0ffc80cf20cfc800f200f340fcd0c3c80303
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 2627159487
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf20f0cc0fc0c40fd00000fc00c40f2
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 2627175487
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc703dccc70310cc70f10ff0fc003f0cc000000c00f00031
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfcf3c3c3c3303cccf33cb3fd03cb0fdccf40fd0ff4ff2
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 2627191487
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc0f40fdc3f403100000fc0ff3031
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cccf0f3cff203c8cf20fc83c3
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 2627199487
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf20f0cc0fc0c40fd00000fc00c40f2
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 3929447487
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3032ccc4f3130c4031c0c433103f303cccf33000003000c3030fc
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf3c3c3cf3f0c3c3cf0cc0f3c0f0ce300ccf203cb0f20338cc3
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 3942247487
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cb0f233cb03230c7c3103c803103f30fc30f0000c00303cf0f3031
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc0f3f0ffc30f3c3c3330fcc3300f0fe33fbcfef00f3c3
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 3961447487
noncomputable def c345tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30310ff33fc00c40fc0003000c0f30fc
noncomputable def c345tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3c8ff133c43f1cfc7032
noncomputable def c345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c345tll c345tlr
noncomputable def c345trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fecfc8ff2c0fb0fe
noncomputable def c345trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3cc0f0f0f3c33f0cccf
noncomputable def c345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c345trl c345trr
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c345t⟩
theorem c345tll_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tll.values = true := by
  decide +kernel
theorem c345tlr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tlr.values = true := by
  decide +kernel
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c345tll c345tlr (by decide +kernel) c345tll_closed c345tlr_closed
theorem c345trl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trl.values = true := by
  decide +kernel
theorem c345trr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trr.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c345trl c345trr (by decide +kernel) c345trl_closed c345trr_closed
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 5187047487
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303cb0f233c803100000fcc3f3031
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3c0cf0f3c00f0f0f3c33f0cc0f
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 7750247487
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3303c0f20338c0303f0031000300000f0c31
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 7756647487
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f300c00e03380c300c803130c403c000300003f00f2
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 7759847487
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f0338c030f0c03130c403c000300003f00f2
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 7766247487
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc403c03f330000030000c030c0
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3c3303cc033cc40f20338f03
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 7769447487
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c40fc00c70c00003000cc0003c
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c3c3303cc033cc40f20338f03
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 7772647487
noncomputable def c352tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x22149c58f640083e47d085229c196953027d08624865a54c89f4218920000020000258f640000080000856470000022149c1591c00000000000008019695300000002000083e40000002820000001f42149c20
noncomputable def c352tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x851c08865a55f42189f3100020f00000a7e4400083d085229f91000000000002140400000108527050100865a42148a55f0000020029f4198400000848a7d06610865a54000009f31
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 9454150731601276) c352tll c352tlr
noncomputable def c352trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x49c147200c000864009f4216a0002198627d085a800000000851c80300000885229f40f802196800027d05600000000a7d08488000001229f4212200000800029f40f802196908627d056
noncomputable def c352trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x889f421499c00083c00000a45b00020f42149c916c00002027d0852672196957d085230ac000864000a7da43000219000002585c00086508527161721969500000030ac000866148a7da43
noncomputable def c352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 45047367683) c352trl c352trr
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 142971324162) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 4 6 0x7d086289f42109f42142189f85229f00029f00009f42149c7d08528627d048a7d000a7d00027d042148a00000a852705000085000002000000), (unpackWindows 6 4 6 0x865a00021921969500020f000008000000), c352t⟩
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 3) c352tll.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 3) c352tlr.values = true := by
  decide +kernel
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 3) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 9454150731601276) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352trl_closed : every (GhostNGram.checkLocal c352M c352S 3) c352trl.values = true := by
  decide +kernel
theorem c352trr_closed : every (GhostNGram.checkLocal c352M c352S 3) c352trr.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 3) c352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 45047367683) c352trl c352trr (by decide +kernel) c352trl_closed c352trr_closed
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 3) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 142971324162) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 7775847487
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3100f00fc00c40c00003000cc030c0
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3c0c3c3303cc033cc40f20338303
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 7782247487
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c40fc00c4c3c000300000f3c3c
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fc030f0fcfe03c80fe33f8c03
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 7788647487
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c800f2000c43031cc0c4033c30cf0003c00000c000300f000fc
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33f30c300f0c300f0c00f3003cc0f800fe303f830c3
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 7791847487
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3303c0f203f8c0303f0031000300000f0c31
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 7798247487
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c400fc033f0003130f00003c00000c00000f000c3c
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3f0300f0c300f003f80cfe0fcc400f2033c83003
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 7801447487
noncomputable def c358tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fc00ff00f3c33cf000fc300f0033c00000c000000f0c33c
noncomputable def c358tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1cffc433f1ccfc40ff10c0c7303103ff0cffc000c403f1
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c358tll c358tlr
noncomputable def c358trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30cf0f30030c30f30c303ff8cffe03fc800fe303f83003
noncomputable def c358trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcfcff3f30cf0cf3f33cf0c03f300f03f0c3fc3cff0c30cf
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209859) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c358t⟩
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tll.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlr.values = true := by
  decide +kernel
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trl.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trr.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209859) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 7804647487
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x800a7da3d90000021229f68f643e454c89f4618920000020000258f640000088527163d90000022149c1591c0000007d18527080020f90000000a080000000000000800f915300000002000000080000856470f9153027d186248
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x83d185229f910000000000851c0883e454000009f3120f9157d18627cc400083c000029f9100000848a7d166100000000000085010083e400000a55f0020f9118522957c00000800a7d16610000001185270501
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 9281111969794672) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x127051c80300000029f461200c00083c009f4619200020f8627d1864800000000851c80300000885229f44f8020f9000027d15600000000a7d18488000001229f4612200000800029f44f8020f9118627d156
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x83c000a7e46b00020f85229f91ac000866148a7da4700020f000002916c00083d18527245b00000809f46148fc00002227d18523f00021946149c585c83e454000000c2b20f9157d185230ac000864000a7da47
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 147609436067351) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 142971324162) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 4 6 0x7d186289f46109f46146189f85229f00029f00009f46149c7d18528627d148a7d100a7d10027d146148a00000a852705000085000002000000), (unpackWindows 5 4 6 0x83e420f91500020f000008000000), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 3) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 3) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 3) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 9281111969794672) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 3) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 3) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 3) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 147609436067351) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 3) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 142971324162) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
