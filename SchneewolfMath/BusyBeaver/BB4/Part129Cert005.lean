import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part129
noncomputable def c746M : Machine 4 := unpackMachine4 749331297
noncomputable def c746tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf330fccc3c3300ccc3333000cc30330000c330303c0c0c330
noncomputable def c746tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc33c30c0cc33330c00c33030ccc030f00cfc030c30c
noncomputable def c746tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c746tlll c746tllr
noncomputable def c746tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc1303343cc1cf304fcc1c3304ccc10030700c103307ccc1
noncomputable def c746tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3343ccdcf334fccdc3334cccd0c33730cd03337cccd
noncomputable def c746tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c746tlrl c746tlrr
noncomputable def c746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258828) c746tll c746tlr
noncomputable def c746trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c2f030bf3020030b00c20cc0b3302c0c08c302f0c08f302
noncomputable def c746trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfb033e30cfbc33e000fb003ec3308ccc2f3308033e
noncomputable def c746trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c746trll c746trlr
noncomputable def c746trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cf00f3303cfc0f3f00cc30333ccfbf33e300cc00f3
noncomputable def c746trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cc3cf3cf3ccfcf3c33ccccf33c3cff0f3033cfccf3
noncomputable def c746trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c746trrl c746trrr
noncomputable def c746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209726) c746trl c746trr
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c746t⟩
theorem c746tlll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlll.values = true := by
  decide +kernel
theorem c746tllr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tllr.values = true := by
  decide +kernel
theorem c746tll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c746tlll c746tllr (by decide +kernel) c746tlll_closed c746tllr_closed
theorem c746tlrl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlrl.values = true := by
  decide +kernel
theorem c746tlrr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlrr.values = true := by
  decide +kernel
theorem c746tlr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c746tlrl c746tlrr (by decide +kernel) c746tlrl_closed c746tlrr_closed
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258828) c746tll c746tlr (by decide +kernel) c746tll_closed c746tlr_closed
theorem c746trll_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trll.values = true := by
  decide +kernel
theorem c746trlr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trlr.values = true := by
  decide +kernel
theorem c746trl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c746trll c746trlr (by decide +kernel) c746trll_closed c746trlr_closed
theorem c746trrl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trrl.values = true := by
  decide +kernel
theorem c746trrr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trrr.values = true := by
  decide +kernel
theorem c746trr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c746trrl c746trrr (by decide +kernel) c746trrl_closed c746trrr_closed
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209726) c746trl c746trr (by decide +kernel) c746trl_closed c746trr_closed
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 749331337
noncomputable def c747tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff000030f0f03f3c0f3f03f0c0f330000c0f030030c0ff30
noncomputable def c747tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0c3c330f30c03c303f0c3f030030c3c0300c0c0f030330c
noncomputable def c747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c747tll c747tlr
noncomputable def c747trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc2000f83fcd00c0800c20c3343ccd3cf30ffcc0030433cd
noncomputable def c747trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc30f30f3cc33f30f0cc333300cf80f3e0c0cc3f33
noncomputable def c747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c747trl c747trr
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64716) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c747t⟩
theorem c747tll_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tll.values = true := by
  decide +kernel
theorem c747tlr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tlr.values = true := by
  decide +kernel
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c747tll c747tlr (by decide +kernel) c747tll_closed c747tlr_closed
theorem c747trl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747trl.values = true := by
  decide +kernel
theorem c747trr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747trr.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c747trl c747trr (by decide +kernel) c747trl_closed c747trr_closed
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64716) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 749331357
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x190c08067000058e6416000f0940030f16939a3983c5a505cc80078b2c0000000c8060b4800018000000000601cb48000180019c01e2cb0ce58003c25
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xce580004836416000120c147007865a751c01e196a8e60003862751d8b4a8c800a0f1674a000c000dc4800062d2a1a051d8b4a8ca8ea0f1674a
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1977832441230) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c580018000), (unpackWindows 11 3 5 0x1475000a3990751c0a3806751cc6416672c0030000), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1977832441230) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 749331377
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc030200308003e0030430cd000c0f03000c300c02
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 749331437
noncomputable def c750tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f0fcfc3fcf00f3c0fcf00cfc030f03c3c3f030000c0f03003cc3f0f0
noncomputable def c750tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fcfc3f0ff3c03cf03f3cffcf0333c3ccf3f03c3ffc3fff000cf3f33c
noncomputable def c750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c750tll c750tlr
noncomputable def c750trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd3cf37f0cd0c334f0cd00f37fffc00307f3fcff3f0f3fc3fff00cc1
noncomputable def c750trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc3ff3000f80f3e0c0cc030200308ffcd03f343fcdfff340cc2
noncomputable def c750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c750trl c750trr
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c750t⟩
theorem c750tll_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tll.values = true := by
  decide +kernel
theorem c750tlr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tlr.values = true := by
  decide +kernel
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c750tll c750tlr (by decide +kernel) c750tll_closed c750tlr_closed
theorem c750trl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trl.values = true := by
  decide +kernel
theorem c750trr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750trr.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c750trl c750trr (by decide +kernel) c750trl_closed c750trr_closed
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 2) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 749331457
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd0304cc1f304f3cfcf3c3c00c3c300cf3c01
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cff3e30cfc33f0f833e030803e30f8f3e
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 749331477
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03ec0fb0c23c080c23308302c304ccdccf0030f0c033c0307302
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 749331497
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cc03e0c080c230ccccdfcf00c10cf0030f0c3c3c3cf3ccd
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 749331557
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33400c103304033c000c0f0303c0f0f33c
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cc30330c3cc003e00c0800c203308033e
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 2) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 749339217
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x190c08066000058e639c01da8b40030ed4831931c3b520e4cc58003b257396000ec95cb48000180000000006018b480001800000000c8040660076a2d
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcc580004837396000120c1260076752649801d9d4a4c7000375a64996a424e80090ed4642000c000d8480005a9091a04996a424ea4c90ed4642
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1711276033422) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b500018000), (unpackWindows 11 3 5 0x1264800931ce931cc93012600cc7396662c0030000), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1711276033422) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 749347237
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3307cc13337c0c00c3030f0c00c1
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e030803e0cfbf3e
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 749347257
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020c0b002f33400230080c1c307c0c00c3c30c004ccd
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33cfbf3e30cc03e0cf80c23c0bf02c30b33e
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 749347277
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc0bccd000b00203070c100c3c30f030ccd
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf3efcf8c3300f833efc080c2c30b33e
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 749347297
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302c334ccdf3340c1c307c3000c0c30f0300cd
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3fcfb03330cc33eccfb0c2fc080c200f8f3e
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 749347337
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3333cc03e0c080c20cfbc0c030400c00c3c303030ccd
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 749347357
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf3030803e0cf8c0d3337c0c00c3c300304302
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 749347377
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef33430203080c100c3c30f030ccd
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3ef0f833e3cf8c33
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 1) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 749347437
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf330cccf33cf803e0cfbf3e0c08ccdf337c3c00c3c3003040c2
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 749347457
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc23337ccd0c0bc0100c3c30f0f00c1
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 749347477
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0b302000b002f00b0c13337c3c00c3c300307ccd
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccf3efcf8c3300f833efc080c2c30b33e
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 749347497
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cff3e0cf8f3e30cc0c2f3343020304030f0c3c3c333403e
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 749347557
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3333cc0c200f833e0304ccd00c3c30f0f0302
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 3309355217
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f030803e30ccccd00c3c300304302
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 4589355217
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f030803e30ccccd00c3c300304302
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 8429355217
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x331637bed94cc5bdefb653316000ec94000000320100016a46464cc5806fb6562f237bdf618bc80037d862f201bdf600030ed48b0000000006018b48000180000cfb522c18bcbdef7d8
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcc58df6cd33316f7db34c0663df6a2f019801da8bc0660df6a2f331601db34c0663ed45c6000d6a459280030003612000148c8c08066000058e01983b51718cc58000483
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf7d86fb00767da83b52d48bdef1bde01bc0018000), (unpackWindows 4 3 5 0x198662c0030000), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 9709355217
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x661c0001638003000361293303b520e4000006430201980001638cc58003b25c396000ec95cb48000180000000006018b480001800000000c8040030ed4831
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x660076a2f661c01da8bd9265a909623316000120f0e58000483649801db14a4cc000375a00243b5190a4c90ed4642049801db1481265a90962
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94963994) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b500018000), (unpackWindows 11 3 5 0x126624c90012661cc93012600ccc396662c0030000), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94963994) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 10989355217
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c00c2000f830330c3340c02000c0f030003040302
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 12269355217
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3defa25000177be8940088e977d00000000c804cc58003a250012f7bdf40004ddef7d0000000006018b4800018001a201d2f20004d2ef7d0
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc3a4a2cc0005df448300014bd226c066007492f000c000d848cc58000483000c3a5e9140000064302019800016380003df4483
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86964805) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3a5c03a52efbbdef7bc0018000), (unpackWindows 4 3 5 0x198662c0030000), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86964805) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 14829355217
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0c0cc0f33003080fcd00c08003e0c3343ff00030430f0000c0f0300cfc003cd
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 17389355217
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccfcc330cfc03ec308cc2c0f8f020c0b302c304030f0c00c133340c2
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 749371237
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3307cc133f7c0c00c3030f0c00c1
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc3333ccf3e030803e0cfbf3e
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 749371257
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008cfdf3f4002c0040c100c3c30f0330c1
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33030b0c200f8f02f008302cc0bf02
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 749371277
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8cfdf3f40c100c3c30f0330c1
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200fbf020c0b3023c080c2
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 749371297
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f70c103f70fd3033c0c00c0c30f0c00c1
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c30803ec0cff020c0b3023c080c2
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 749371337
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cccfd0c080c23033c0c00c3c3000300c1
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 749371357
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc302030803e0304c3d00c3c30f030cfd
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 749371377
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccc3e030803ef0f8cfdf3f7c0c00c3c300304302
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 749371437
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc302030803e0304cfd00c3c30f0f3cfd
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 749371457
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3330f80c200fbc3ef3f40c133f7c3c00c3c30f004302
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 749371477
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300233f7cfd00080c100c3c30f0f30c1
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0c200fbf020c0b3023c080c2
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 749371497
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc302030803e0304cfd00c3c30f0f3cfd
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 749371557
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80c100c3c30f0f0cfd
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 749379217
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3330f80c200fbc3ef3f7c3d33f7c0100c3c300304302
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 749387217
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc0c200fbc3e33f7cfd00c3c300304302
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 3309395217
noncomputable def c790tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300bcfd000b00203070c100c3c30c004cfd
noncomputable def c790tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc30803e30cff020c0b3023c080c2
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c790t⟩
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tl.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 1) c790tr.values = true := by
  decide +kernel
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 4589395217
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00bcfd000b0c100c3c300304cfd
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c03e30cc0c2cc08f02fc0b0c2
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 5869395217
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b0fd33f7cfd03070c100c0c30f0c00fd
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0ccc33303f0c23c0bf02030803e
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 9709395217
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03c03e0c080c230cfc3d33f40c100c3c3030f7cfd
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 10989395217
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03fc3e00f8c3e30cfcfd0c080c100c3c3033f40c2
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 12269395217
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30cc03e00cc00f0c080fd33f7c3000c0c3003040c2
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 14829395217
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0c200f8c3333f7cfd00c3c300304302
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 16109395217
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3ff0f803e30f8c330c08cfdf3f7c0100c3c3003040c2
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 17389395217
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f3f4002c00b0c100c3c300304cfd
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03e30cc0c2cc08f02fc0b0c2
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 18669395217
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fc0c200f8c3333f7cfd00c3c300304302
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 22509395217
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f030803e30cccfd00c3c300304302
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 23789395217
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03e33f8c3333f430200c3c3003040c2
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 749411237
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cccfd0c080c203303cc00c3c3000300c1
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 749411337
noncomputable def c803tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff000030f0f03f3c0f3f03ccc00f30000c0f0303f0c0ff30
noncomputable def c803tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccc00f303f0c3fc30f0cc3f030330c3c0300c0c0f030f30c
noncomputable def c803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c803tll c803tlr
noncomputable def c803trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc20330833fd0fff403020330430fd03f30ffcc003043cfd
noncomputable def c803trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcc3f330c3cc3cf30c0cc3c33030f8033e03cf83333
noncomputable def c803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c803trl c803trr
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c803t⟩
theorem c803tll_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tll.values = true := by
  decide +kernel
theorem c803tlr_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tlr.values = true := by
  decide +kernel
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c803tll c803tlr (by decide +kernel) c803tll_closed c803tlr_closed
theorem c803trl_closed : every (GhostNGram.checkLocal c803M c803S 2) c803trl.values = true := by
  decide +kernel
theorem c803trr_closed : every (GhostNGram.checkLocal c803M c803S 2) c803trr.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 2) c803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c803trl c803trr (by decide +kernel) c803trl_closed c803trr_closed
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 2) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 749411437
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33030803ef3f40c133f43023ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 749411457
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80c100c3c300ff0cfd
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 12269419217
noncomputable def c806tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x63800df6cb400000000c40100000c85f5064638b0000df2500665230c85c001990d2321700000000000c00e2c90000030000664c30c85c005990034a170
noncomputable def c806tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x7db5161a0000217d41808018e00000b0e000180003384800160d285f6500001285f5164000630c85f650001923217d94000000310602
noncomputable def c806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 26004083769) c806tll c806tlr
noncomputable def c806trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x648c7193b0063834a145f8638b0000090300018c31c64ec018e30c8517e00018c85f394800064a17ce520163800df45b8018e48c8517e
noncomputable def c806trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x639100348c8718e44c30c321c639148c30c8718e44348c321c058e00349c4700638c30c711c018e48c31c4700638348c711d63910000d27f
noncomputable def c806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94709946683) c806trl c806trr
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 94723558994) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x34a148c84c3214a17cc85f0037c37db00348348c48c30c30c0000c0000), (unpackWindows 6 3 6 0x58058e00638638b000180000), c806t⟩
theorem c806tll_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tll.values = true := by
  decide +kernel
theorem c806tlr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tlr.values = true := by
  decide +kernel
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 26004083769) c806tll c806tlr (by decide +kernel) c806tll_closed c806tlr_closed
theorem c806trl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trl.values = true := by
  decide +kernel
theorem c806trr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trr.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94709946683) c806trl c806trr (by decide +kernel) c806trl_closed c806trr_closed
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 94723558994) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 16109419217
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4302f3f43fd3ff43c1f0f7c0100c3c300304cfd
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcc33f0ccc3ff0f80fe0f0803e30f83fe
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 17389419217
noncomputable def c808tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcff433fd3cff403fd3c3f7f0fdc0ff7cfc103f070fc10030400303c0c3f030c030430fd
noncomputable def c808tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc0b0f02f3c0bc30200c0b030203c08f002c000bc002ffff70ffd0fff4fffd0000bf002
noncomputable def c808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c808tll c808tlr
noncomputable def c808trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff8f0fefc3f800fe3c0fbf03ec03fbcfc203f0b0fc2c0f0800c2c030803c2f0f08003e
noncomputable def c808trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffff3ff0fffff0fffc0fc30ff0cffff033ffff83033c3ff8f3fefcff80ffe3fff8303f
noncomputable def c808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197630) c808trl c808trr
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261890) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fcc00), c808t⟩
theorem c808tll_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tll.values = true := by
  decide +kernel
theorem c808tlr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tlr.values = true := by
  decide +kernel
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c808tll c808tlr (by decide +kernel) c808tll_closed c808tlr_closed
theorem c808trl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808trl.values = true := by
  decide +kernel
theorem c808trr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808trr.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197630) c808trl c808trr (by decide +kernel) c808trl_closed c808trr_closed
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261890) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 18669419217
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30203083fd3ff7ffd0f04cfd00c3c300307cfd
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff30cfc3300f80fe0ff8c3f
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 22509419217
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08cfd0ff43c100c3c3003040fd
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3fe0f0803e03f8c33
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 23789419217
noncomputable def c811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3fe00f80fe30cc0c20ff43020f04030f0c00c133f43c2
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  decide +kernel
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 3309427217
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0233f4302cc0b0c100c3c30030703d
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f3fe30cf03ec308cc200f83fe
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 4589427217
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f3fe30cf03ec30803e0ff8f020c0b302c304030f0c00c133f40c2
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 5869427217
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2c30b30233f43023c0b0c103f7c3000c0c3003070fd
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f333cc3300cf033c03f0fe0ff803ecf08fc203fb3fe
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 12269427217
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x12ff6868067000058e000c000dc4800000643020001267fb740030e5fedd0000cff4c08ce58003ea501ae01cbfa00000003201002f2633fa0000000018072d2000060000bb18cfe8002e3933fa0000319fedd
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x52201c99fc068c98c67f01a239319fccec80039770001266af4c0670072d6701a2c6319fc003498cd47000c396aeec003318cd473396000120c003319f8f6000d267e3d800a0e5f8f60000c66ae6c00a0e4cd47
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27649367214) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xe5f933ec67c0390e4c9318c6300018000), (unpackWindows 5 3 5 0x14019c672c0030000), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27649367214) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 16109427217
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30fbcfd0c080c20307c3d00c3c30f004cfd
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff3ffbffe33fbcfe0ff8c33
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 17389427217
noncomputable def c817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3333ffffe0ff8ffe30cc03e0c080c233f4030f0c00c1f3f7c3e
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c817t⟩
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  decide +kernel
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 18669427217
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fcc333ffbffef0cc03e0c080c233f4030f0c00c1f3f43fe
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 22509427217
noncomputable def c819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3fe00f80fe30cc0c20ff430203f4030f0c00c133f43c2
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  decide +kernel
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 23789427217
noncomputable def c820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03e0ff8c3333f430200c3c3003040c2
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  decide +kernel
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 4589435217
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302000b0020c0b0c100c3c300304cfd
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cc0f0f3c0fe030b0c200f8c33
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 10989435217
noncomputable def c822t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f00f3c00fe00f08003e0c0cc030203c0800c1000c0f0300c3f400c2
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c822t⟩
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  decide +kernel
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 16109435217
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff030803e30cccfd00c3c300304302
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 17389435217
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc08f02c00bc020c08cfdf3f40c100c3c30c304002
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f0fff3ff33fbcfe030b0c200f8c33
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 18669435217
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fc03e0c080c233f4030f0c00c1f3f4c33
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 23789435217
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30cc0fe0ff8c3f0f0830203080c100c3c3033f403e
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 813283217
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3ef0f8c330c080c200c3c01030403e
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 877283217
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c330308f02fc0b0c20c0b002f00b0c100c00c1000b302
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 941283217
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3300f8c330c0803003040c2
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 1069283237
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c000c0330302
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 1069291257
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f800d00c00cc0304302
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 1069299257
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc302030803e030400d00c00cc0004002
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 1069307257
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f800d00c00cc0304002
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 1069331257
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f800d00c00cc0304302
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 1069339257
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc302030803e030400d00c00cc0004002
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 1069347257
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f800d00c00cc0304002
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 1069371257
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403d03330cc00c0c303033001
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc0c2c30803e0c0b302000b0023008f02
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 1069379257
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330c080c200f80c100c00cc300403d
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 1069387257
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0c200f8f020c0b302030b00200f4002030403003330ccc304c02
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 1069395257
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f803d00c00cc0304302
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 1069419257
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f803d00c00cc0304302
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 1069427257
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f803d00c00cc0304302
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 1069283277
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33030803e03040300330302
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 2349283297
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e30cc30200c00cc03040c2
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 3629283297
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f8c33030400200c00cc0004302
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 10029283297
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0c200f8c33030400200c00cc0004302
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 16429283297
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e30cc0c100c00cc3004302
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 22829283297
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03e30cc30200c00cc03040c2
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 1069283337
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30203f3000c10330400cc000c0033003cc003cc
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30c3cc3cf30cfcc0f3e03308003e00cf83033
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 1069283357
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303300c0800c2000f800c1000c000cc00c040c02
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 2) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 1069283377
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33030803e03040300330302
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 2349283397
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f04cc10f073ccc3303cc030730ccfc300c03c0030c0c3330c3c00cc
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3c3cccf3fccf3333ccc0f30cc0fe0ff803e03083c20cf8333
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 1) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 16429283397
noncomputable def c853tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16acc804ce5c631b74019d18c6dd00000003201019c0026cb0ce58131b740000000060000026d599800011b566600672631b74
noncomputable def c853tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3000371200000190c080005664302019c0001638cecc63165933b204c5964ceca63165972f698c5965cbdc631659
noncomputable def c853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1975013906009) c853tll c853tlr
noncomputable def c853trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x674636caf339718b3bb8ce58000483019c98db2bc067462cee6019c9b5573806746d55ce019c98b3b98ce5812ceee
noncomputable def c853trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xce5c636dd7000c04daaec0034636abb339604db75dcbec6318b333ba04c62cdcbea6318b333ba98c62ccceec6318b3
noncomputable def c853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1975282342067) c853trl c853trr
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900413202) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x118d809b46d54dab6ace318a631026200240018000), (unpackWindows 4 3 5 0x19c672c0030000), c853t⟩
theorem c853tll_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tll.values = true := by
  decide +kernel
theorem c853tlr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tlr.values = true := by
  decide +kernel
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1975013906009) c853tll c853tlr (by decide +kernel) c853tll_closed c853tlr_closed
theorem c853trl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853trl.values = true := by
  decide +kernel
theorem c853trr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853trr.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1975282342067) c853trl c853trr (by decide +kernel) c853trl_closed c853trr_closed
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900413202) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part129
