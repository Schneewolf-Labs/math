import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part195
noncomputable def c623M : Machine 4 := unpackMachine4 9678903217
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2c33400d03340f203c4c31f0c403100c0c30c0c70f1
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03fccec338ccec0ccc0ef038ff20fcb3f2ffc80ce
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 9678911217
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203c80cdc3370f203c4c31f0c403100c0c30c0c70f1
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f00f00ccccef33b0330338c0ef03bff2cfc8ff2003b0ce
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 9678919217
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cb0cdc3c40cd03c8c31f0c403100c0c30c0c40f1
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03fccec338ccec0ccc0ef038ff20fcb3f2ffc80ce
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 9678935217
noncomputable def c626tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f0cccc03f30cfcc00330000c33030cf0c03330
noncomputable def c626tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd003c40cf1303343031ccfc33ff0000c43c31
noncomputable def c626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c626tll c626tlr
noncomputable def c626trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cce0f03800ce0c33803f230f34cfcd003c8300e
noncomputable def c626trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0f0303ccc0f30c3c000f330ccc33333cccc00f
noncomputable def c626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c626trl c626trr
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c626t⟩
theorem c626tll_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tll.values = true := by
  decide +kernel
theorem c626tlr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tlr.values = true := by
  decide +kernel
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c626tll c626tlr (by decide +kernel) c626tll_closed c626tlr_closed
theorem c626trl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trl.values = true := by
  decide +kernel
theorem c626trr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trr.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c626trl c626trr (by decide +kernel) c626trl_closed c626trr_closed
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 9678943217
noncomputable def c627tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc73cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c627tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcd30334cccd30f343f31030c43c310ccc400f1
noncomputable def c627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c627tll c627tlr
noncomputable def c627trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc33033383cce300cc00ce00fc8300e0f03830ce
noncomputable def c627trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0f00c3cc30f03c3c0c0f33ccc000f3003ccc0f
noncomputable def c627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c627trl c627trr
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c627t⟩
theorem c627tll_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tll.values = true := by
  decide +kernel
theorem c627tlr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tlr.values = true := by
  decide +kernel
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c627tll c627tlr (by decide +kernel) c627tll_closed c627tlr_closed
theorem c627trl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trl.values = true := by
  decide +kernel
theorem c627trr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trr.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c627trl c627trr (by decide +kernel) c627trl_closed c627trr_closed
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 9678951217
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf23ccbf320cc80cdc33733203c4c31f0c403100c0c30c0c70f1
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fc0cc00f33380cec33bcce3038ff2ffc83f233cbcf2cfcbc0e
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 9678959217
noncomputable def c629tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff03f3c333f03cfc33f30000c33030cf0c0f0f0
noncomputable def c629tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcd30334cccd0cf343c31000c43031030c400f1
noncomputable def c629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c629tll c629tlr
noncomputable def c629trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc330c3383cce300cc3c0e003c803f20c03800ce
noncomputable def c629trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3ccc0f03c3cc00f33ccc3f330003c0c0f
noncomputable def c629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c629trl c629trr
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c629t⟩
theorem c629tll_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tll.values = true := by
  decide +kernel
theorem c629tlr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tlr.values = true := by
  decide +kernel
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c629tll c629tlr (by decide +kernel) c629tll_closed c629tlr_closed
theorem c629trl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629trl.values = true := by
  decide +kernel
theorem c629trr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629trr.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c629trl c629trr (by decide +kernel) c629trl_closed c629trr_closed
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 9678983217
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2c3f4c3d03f40f203c4c31f0c403100c0c30c0c70f1
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03fccec338ccec0ccc0ef038ff20fcb3f2ffc80ce
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 9678991217
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cb0fdc3c40fd03c8c31f0c403100c0c30c0c40f1
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03fccec338ccec0ccc0ef038ff20fcb3f2ffc80ce
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 9678999217
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c403100c0c30f0c3031
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f233f7cfd03c80fdc0f4c3df0f70fd
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c632tll c632tlr
noncomputable def c632trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ce303bc0e0338ff2f3c83f2cfcbff2
noncomputable def c632trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f00f303fc33f33b03330cc00f
noncomputable def c632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c632trl c632trr
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632trl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trl.values = true := by
  decide +kernel
theorem c632trr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trr.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c632trl c632trr (by decide +kernel) c632trl_closed c632trr_closed
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 9679015217
noncomputable def c633tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0000c40ff00cfc333f00ffc33f30cc3c33c30000c33030cccc33cf0
noncomputable def c633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff400f2333f4c3fd03ff400f103fc43331030c43c310fcc4c0fd
noncomputable def c633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c633tll c633tlr
noncomputable def c633trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330ccc3330cf383fce300cc30ce033383c0e03fc8300e003383cce
noncomputable def c633trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3ccfcf33c3cc0cf3333c030f30c3c0c0f0003cc00f3303c0f0f
noncomputable def c633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c633trl c633trr
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c633t⟩
theorem c633tll_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tll.values = true := by
  decide +kernel
theorem c633tlr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tlr.values = true := by
  decide +kernel
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c633tll c633tlr (by decide +kernel) c633tll_closed c633tlr_closed
theorem c633trl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trl.values = true := by
  decide +kernel
theorem c633trr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trr.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c633trl c633trr (by decide +kernel) c633trl_closed c633trr_closed
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 9679031217
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cb0fdc3c40fd03c8c31f0c403100c0c30c0c40f1
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03fccec338ccec0ccc0ef038ff20fcb3f2ffc80ce
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 9742887217
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203cb0f233cbc3103c703100c003130c70f1
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cccef33b033f0380ce3fcbff2303b0ce
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 9870887217
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc8cf203cb0f2f3cbc3103c703100c003130c70f1
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fc0ccc33f0cf0ce333bc0effc8c0e033bcce
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 9998935217
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c380f203c43cd0fc803130c4cf000c03303fc0f31
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3f0f3cfcf0333338fcecccc00f
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 9998959217
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3038f0e03c83f10f343f23cc403130c4cf000c00f03fc00f1
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3f333c3cf0333338fce0ccf3f3
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 9999015217
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f230383fd03c43f103c803130c43f000c0cf03fc0f31
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3f333c3ccfce0338ccec0cf3f3
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 9999039217
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3038f0e03c83f10ff43f23cc403130c43f000c0cf03fc00f1
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3f0f30fcf0333338fcecccf3f3
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 10190887217
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce3f38f0e0fc8c0e0338f3103c4c3100c00310cc40f2
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0c3f30fc33cff3003ccf3cccf0f3cfcf00f
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 10254887217
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f0fc8cce30c803003c7c32
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 11598887217
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff10fc80f133c43f1c3c03f000c303003c33f0
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0c0cf030f38fce300f00f
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 11662887217
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f233cbcf203c70f100c0031c0c40f2
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f003300fc03f038cce3fcbff2303bcce
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 11918887237
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f3338c0303c403000303f2
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 11918887277
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0f100cb0323033c0c00c000cc0300f1
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff338c03f00fff20fcb3f23fc8cce
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 11918887297
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c003300c3f200c000c03c4cce
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 11918887337
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f3338c0303c403000303f2
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 11918887377
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30033003ff03200fc830ce000c83032000c0000c003c4f032
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 11918887397
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c003300c3f200c000c03c4cce
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 11918887457
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03ccce000cc0303c43f200c003c30c40ce
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 11918887477
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00f00f0fc8cce300c0f130c8c3c00c003cf0f3c32
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 11918887497
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f3338c0303c403000f03f2
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 11918887537
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cc033c0f30f33383f10fc803c00c00f003c4fce
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 11918887557
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f3338c0303c403000f03f2
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 11918887597
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cc03030f00f03c43f200c033000f0cce
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 11982935217
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f3338c03003403003c43f2
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 11983015217
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cc033c0f30f333803d0fc80f100c00f00fc4fce
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 12238903217
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdc0340cdc3340f1c3c7c3000c0c3000c400d
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cf00ff33b03330cfff2303b3f2c3c83f23fc8cce
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 12238911217
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c03330cfc33c038cce3fcbff2003bcce
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 12238919217
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce30ccccd00c3c3003c43f2
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 12238959217
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340f13fc3ff00337f3033c3c3000c0c303cc3cf0
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03c30fcc3cc330cccfce0fc8cce00ccf33
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 12238983217
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33c03fcce0fc8cce30cfc3d33f7c3100c3c3003c7cfd
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 12238991217
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0fd33f7cfd03c70f100c0c30f0c00fd
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f03330cfc33f038cce3fcbff2303bcce
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 12238999217
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f003c03330cf00f0fc80fd33f7c3000c0c3003c4cce
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 12239023217
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff43f133f7ff000c3c30f3c00f1
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cc330fc8cce3f38f33
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 12239031217
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd0fc80f133f43fdf3c0ff000c3c3033c3ff0
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf0cccf330f38fce30cf00f
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 12302887217
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f3338c3303c4030f0c43f2
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 12558887237
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccce30cc0f100c000c03303f2
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 12558887277
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33383f2003830e03300f100c00f00fc03f1
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cf3ccc0f300ccc330ccc3f3
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 12558887297
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383f233380f100c00f003303f1
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00f30ccf33003c30f
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 12558887337
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3338c33c03c0f100c033003303f2
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 12558887397
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf3cccc330ccf00f33383f10fc80cc00c00f003c4fce
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 12558887497
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fc8cce3f380f100c00f003f03f1
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cf0fc33cc0f3ccc00fc03f30f
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 1) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 12558887537
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cc333ccf30f33383f10fc80fc00c03f003c4fce
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 12558887557
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f30ccf33cc3c3f233380f100c00fc0fc4fce
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 12558887577
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300f3338c3303c403003f03f2
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 12558887597
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cf0fccc333ccf00f33383f10fc80fc00c03f003c4fce
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 12622935217
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3338c33c03c0cd00c033003c43f2
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 12623015217
noncomputable def c680t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc03cc333ccf30f33380fd0fc80f100c03f00fc4fce
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c680t⟩
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  decide +kernel
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 14094895237
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33b03fffcb3f23fc8ccec3370f1033400c00c0c3003c43f2
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 14094895277
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80cdc3340f100c0c3000330f1
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338ff2f0c83f2cfcbff2
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 14094895337
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccdf3c70f133c40cd303000cc030c3000c3030f0c00f1
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fffcecf38fcec0fcccef338ff20fcb3f2ffc83ce
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 14094895377
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80f100c0c3000330f1
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcccef338ff2f0c83f2cfcbff2
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 14094895437
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33b03fffcb3f23fc8ccec3370f1033403c00c0c3003c43f2
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 14094895457
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c40cdc334c3100c0c3000f00f1
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcce00ff0ce3fcbff20338cce
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 14094895477
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccef338ff20fcb3f2ffc8c3203370cd03c403030c003cc3c7c32
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 14094895537
noncomputable def c688tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f0ff0ffc003cc3c03f000c0c3003c33f0
noncomputable def c688tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1cff0ffcc3f0cfc0ff00f1
noncomputable def c688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c688tll c688tlr
noncomputable def c688trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cf34fcd03370cd0f37fcd
noncomputable def c688trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff3f3bfcef3383cecf3b03f
noncomputable def c688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c688trl c688trr
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c688t⟩
theorem c688tll_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tll.values = true := by
  decide +kernel
theorem c688tlr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tlr.values = true := by
  decide +kernel
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c688tll c688tlr (by decide +kernel) c688tll_closed c688tlr_closed
theorem c688trl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trl.values = true := by
  decide +kernel
theorem c688trr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688trr.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c688trl c688trr (by decide +kernel) c688trl_closed c688trr_closed
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 14094895557
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33b03fffcb3f23fc8ccec3370f1033403c00c0c3003c43f2
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 14158903217
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200340cdc3340f100c0c3000c70f1
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00fff20fcb3f23fc8c0e
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 14222903217
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200340cdc3340f100c0c3000c70f1
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00fff20fcb3f23fc8c0e
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 14286903217
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c80cdc33403203c70f100c0c3000c400d
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0033fcbff2c3c83f2cfc8c0e
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 14350903217
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c80cdc3340f203c70f100c0c3000c400d
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff338003c00cc0ecfc8ff2ffc8cce
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 14478903217
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333400dc0340cd00c40f100c0c30f0c30f1
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0fcc0e333bccecfc8ff203cb0f20fcbff2
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 14542903217
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f200340cdc337c3103c403100c0c3030c70f1
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcccef33b00330380cecfc8ff2ffcb0ce
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 14606903217
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80cdc334c3203c70f100c0c3000c400d
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0033fcbff2c3c83f2cfc8c0e
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 14670903217
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f233340cdc337ccd00340f1c3c7c3000c0c3000c700d
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc03f300fc03c0fcccef33bff2cfc8ff2303b003
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 14798903217
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200340cdc3340f100c0c3000c70f1
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec0cfff20fcb3f23fc8c0e
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 14862903217
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c800d03370cd30c40f100c0c3000c70f1
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcccef33b03330380cecfc8ff2ffcb0ce
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 14926903217
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80cdc334c3203c70f100c0c3000c400d
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0333fcbff2c3c83f2cfc8c0e
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 14990903217
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c80cdc3340f203c70f100c0c3000c400d
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff03330cfc333038ccecfc8ff2ffcbcce
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 15118903217
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cd00340cdc33403103c4cf000c0c30f3c30f1
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf03f3038ccef33b3f23fcb0f2ff340f20fcbff2
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 15246903217
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c80cdc3340f203c70f100c0c3000c400d
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b033ffc8c0e0fcb3f23fcbc0e
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 14158911217
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3380030038ff2ffc8cce0fc80cdc3340f100c0c30c3c73f2
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 14222911217
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0cd03cb0f203c70f100c0c3000c40cd
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff338003c00cc0e3fcbff20038cce
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 14286911217
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c33403230cb0f100c0c3003c40cd
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcce000c00ecfc8ff2ffc8cce
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 14350911217
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3380030038ff2ffc8cce0fc80cdc3340f100c0c30c3c73f2
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 14478911217
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc8c3f230337c0cd00fcb00f1303c73030000c30030003c7c0f1
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03f3c33bf0ce0000f000e0c338f3f20cfcb33f2fcfcb30ce
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 2) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 14542911217
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203c80cdc3370f203c4c31f0c403100c0c30c0c70f1
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f000cccef33b0030338c0ef03bff2cfc8ff2003b0ce
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 14606911217
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c334032c0cb0f100c0c3003c40cd
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce000fff20fcb3f23fc800e
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 14670911217
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff23337ccd0fcb0f10337c3000c0c3003c70cd
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff00c03fc0fc003c00ccce003b00ef338c03
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 14798911217
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3380330038ff2ffc8cce0fc80cdc3340f100c0c30c3c73f2
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 14862911217
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203370cd0fc80f100c0c3030c70f1
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33803300ff0ceffc800e0338cce
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 14926911217
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0cd30cb0f100c0c3003c40cd
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcce00cc00ecfc8ff2ffc8cce
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 14990911217
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0cd0fcb0f100c0c3003c40cd
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc33f0cfcceffc800e3338033
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 15182911217
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff3380330038ff2ffc8cce0fc80cdc3340f100c0c30c3c73f2
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 15246911217
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fc80f2c3c8cf2c3c40cd00c0c3003c70cd
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffcce00cf033303bc0e3fcbff20038cce
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 14094919217
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f3338ff2ffcbcce0fc80cdc3340f100c0c30c3c73f2
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 14094935217
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c73cf0ccfc33ff00ccc03f30000c3303000cc330f0
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc3cce300fcc33f33f3403f2303340ccd30f3430ce
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 14222943217
noncomputable def c720tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031f00c43ff0cffc30031cc3c033f0000c330300c3c333f0
noncomputable def c720tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f31cfcc70f3133cc7cf313ccc7f331f0cc43331cccc40f31
noncomputable def c720tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c720tlll c720tllr
noncomputable def c720tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cdf0f37c0cd00f3703cdc003700cdffcc400f1c03c4c0cd
noncomputable def c720tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf2c33cb30f23c3cbf0f2303cbc0f2c3f34cfcdf3f3430f2
noncomputable def c720tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c720tlrl c720tlrr
noncomputable def c720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c720tll c720tlr
noncomputable def c720trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300e3c03b03f230fcbc3f23f3cbfcf2f33c83cf2cf3c803f2
noncomputable def c720trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce03338ff0effc3830cefcc383f0e0cc3b330e3cc3b3f0e
noncomputable def c720trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c720trll c720trlr
noncomputable def c720trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0c330f0cc003f000cc0c3cf338fcce3333bccce0f33bfcce
noncomputable def c720trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3ff3cffc33f03cff0f3f00cff033f33f0fcfc3300fcc33f
noncomputable def c720trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246723) c720trrl c720trrr
noncomputable def c720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199886) c720trl c720trr
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c720t⟩
theorem c720tlll_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tlll.values = true := by
  decide +kernel
theorem c720tllr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tllr.values = true := by
  decide +kernel
theorem c720tll_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c720tlll c720tllr (by decide +kernel) c720tlll_closed c720tllr_closed
theorem c720tlrl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tlrl.values = true := by
  decide +kernel
theorem c720tlrr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tlrr.values = true := by
  decide +kernel
theorem c720tlr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c720tlrl c720tlrr (by decide +kernel) c720tlrl_closed c720tlrr_closed
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c720tll c720tlr (by decide +kernel) c720tll_closed c720tlr_closed
theorem c720trll_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trll.values = true := by
  decide +kernel
theorem c720trlr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trlr.values = true := by
  decide +kernel
theorem c720trl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c720trll c720trlr (by decide +kernel) c720trll_closed c720trlr_closed
theorem c720trrl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trrl.values = true := by
  decide +kernel
theorem c720trrr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trrr.values = true := by
  decide +kernel
theorem c720trr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246723) c720trrl c720trrr (by decide +kernel) c720trrl_closed c720trrr_closed
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199886) c720trl c720trr (by decide +kernel) c720trl_closed c720trr_closed
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 14286943217
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa2900000e090738000382520e0000e080000e7ccd9000e01f32e400b0073e4539ce0000e09d450003e353ba801f32a76ea007cca905a2000e7c00000000180a29a0000600ee680001800000000ca040770003e35
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1dc01ce9cc00b007c8e776dc000e9cdd45000068f000e39f1d99d45000040301dc0001a3ceed807c76601dc3e67749db70f99dd200003e66c780004f99382dba8000143800380037163ba8000d53b6ed807c766
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe7c00f801cc0018000), (unpackWindows 14 3 5 0x36ed9ddb002db750eea3b6e01dcea2a8a4290741ce739c0038000), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 14478943217
noncomputable def c722tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0cc3c03cf0cf3c03f30000c330300ccc030f0
noncomputable def c722tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd0fcc400f13033433310ffc33ff000cc40f31
noncomputable def c722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c722tll c722tlr
noncomputable def c722trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcce0cc383f0e0c3380cf230f340fcd33f3403f2
noncomputable def c722trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f00cfcc33f03cfccfc33030cccc330f0cc03f
noncomputable def c722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c722trl c722trr
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c722t⟩
theorem c722tll_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tll.values = true := by
  decide +kernel
theorem c722tlr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tlr.values = true := by
  decide +kernel
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c722tll c722tlr (by decide +kernel) c722tll_closed c722tlr_closed
theorem c722trl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722trl.values = true := by
  decide +kernel
theorem c722trr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722trr.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c722trl c722trr (by decide +kernel) c722trl_closed c722trr_closed
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 14542943217
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf340fcd0fcc400f1303343ff00ccc430f0000c330300cfc00f31
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfcc3c333f0cc03f0c3380cce00fc8330e0fc38c0c3
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 14670943217
noncomputable def c724tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc03cf0cf3c033f00fcc030f0000c330300ccc330f0
noncomputable def c724tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f34c0cd0333403cd03cc43f31cffc003310ccc400f1
noncomputable def c724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c724tll c724tlr
noncomputable def c724trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c0cce0f33833030cc383f0e33f340cf200fc830ce
noncomputable def c724trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f00cfcc33f03cfcc03f3330cc3c333f0c0c3f
noncomputable def c724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c724trl c724trr
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c724t⟩
theorem c724tll_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tll.values = true := by
  decide +kernel
theorem c724tlr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tlr.values = true := by
  decide +kernel
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c724tll c724tlr (by decide +kernel) c724tll_closed c724tlr_closed
theorem c724trl_closed : every (GhostNGram.checkLocal c724M c724S 2) c724trl.values = true := by
  decide +kernel
theorem c724trr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724trr.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c724trl c724trr (by decide +kernel) c724trl_closed c724trr_closed
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 14862943217
noncomputable def c725tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc033f0ccfc03cf00c3c330f0cf3c03f300ccc333300f0c000300c0c33030cf0c33f30
noncomputable def c725tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0dccc34cf0dcf037300d33034c30d003c40f310fcc403310c0c43c310ccc4c00d
noncomputable def c725tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c725tll c725tlr
noncomputable def c725trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0e00fc8330ecff340fcd33f340cf230f373ccd00f340ccd3033730cd3333733cd
noncomputable def c725trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f30cfc0f3f330fcc03f030fc033f33fccccf330fcc3cce0c3380cce303cc003f
noncomputable def c725tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c725trl c725trr
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c725t⟩
theorem c725tll_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tll.values = true := by
  decide +kernel
theorem c725tlr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tlr.values = true := by
  decide +kernel
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c725tll c725tlr (by decide +kernel) c725tll_closed c725tlr_closed
theorem c725trl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trl.values = true := by
  decide +kernel
theorem c725trr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725trr.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c725trl c725trr (by decide +kernel) c725trl_closed c725trr_closed
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 14926943217
noncomputable def c726tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d8000f8b4ec9807cba1cb2601f2e859340003e2d051e000e3c19a780038f00000000060268580001803b1600006000000003281
noncomputable def c726tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe000d85b3960e3cbe900000194e080004797382000038f2f440760e3cbe9002801c78f4ecd0071e3dcb3401c78f4f960e3cbe9
noncomputable def c726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940034993) c726tll c726tlr
noncomputable def c726trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe38f19780760f97d4e3e583e5f53b3960f97d4ece731e5f2c8ec98003446000f1e5f2c807cc797cb23e731e5f2cb2c98003446
noncomputable def c726trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce5801c67cf2cd007c7df01d801c67ccf9600719f301d8000163c00a007c7df3e7238f197b39c8e3c65e64d0000163cecd007c7df
noncomputable def c726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33435141726) c726trl c726trr
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 16349726) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe3c00f801c40018000), (unpackWindows 14 3 5 0x32cd1d9ace727ce407c8014cb26764f3961f2c01d8c9a00038000), c726t⟩
theorem c726tll_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tll.values = true := by
  decide +kernel
theorem c726tlr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tlr.values = true := by
  decide +kernel
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940034993) c726tll c726tlr (by decide +kernel) c726tll_closed c726tlr_closed
theorem c726trl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726trl.values = true := by
  decide +kernel
theorem c726trr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726trr.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33435141726) c726trl c726trr (by decide +kernel) c726trl_closed c726trr_closed
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 16349726) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 15118943217
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cd03f340f31003c4c0cd0cfc03ff0000c330300c3c03331
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfcc3f333fccc03f0c3380cce00fc8330e0fc38c0f3
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 14158951217
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c3c40cd00c0c3003c70cd
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0033fcbff2f3c83f2cfcbc0e
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 1) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 14222951217
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc80f20ccb3323ccb0f1033403100c0c3003c70cd
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f03ff038ccef338ff2ffc83f233cbcf2cfc8c0e
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 1) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 14286951217
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f3230cbc320cc80cdc3340f100c0c30c3c4032
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0ffc0e333bccecfc8ff233cbcf20fcbff2
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 14350951217
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32c3c40cd00c0c3003c70cd
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffcce000f003ffcbc0e0fcb3f23fc8cce
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 14478951217
noncomputable def c732tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cd30337c0cd003c730f0cf3c00cf13ccc003300ccc0f030000c33030fc0c3f330
noncomputable def c732tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fccbff32fccc833323ccc83f32f0f37fccd30f343ccdfc3340ccd3f3340332
noncomputable def c732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c732tll c732tlr
noncomputable def c732trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3bf30e00c38f00efc038330e3cfcbfcf200fc83cf23c3cbf0f23f3cbf3f2
noncomputable def c732trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cffc33f300fcccc3f330fc03ff030c00c33030ffccefc3383ccef000c0cc3
noncomputable def c732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c732trl c732trr
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 6 3 2 0xfcf0fc300), c732t⟩
theorem c732tll_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tll.values = true := by
  decide +kernel
theorem c732tlr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tlr.values = true := by
  decide +kernel
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c732tll c732tlr (by decide +kernel) c732tll_closed c732tlr_closed
theorem c732trl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trl.values = true := by
  decide +kernel
theorem c732trr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trr.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c732trl c732trr (by decide +kernel) c732trl_closed c732trr_closed
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 14542951217
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3233cb332c3343323cc80f1c3c4c3100c0c30f0c40cd
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f333bccec00fc0e0338ff20fcb3f2ffcb0ce
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 14606951217
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c8332c3c40cd00c0c3003c70cd
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0ffc0e333bccecfc8ff233cbcf20fcbff2
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 14670951217
noncomputable def c735tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc3fc300ccc33330fc0c33c30000c330303c0c0fc30
noncomputable def c735tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33334f0cdfc3340ccd30337c0cdcc3c33cf0003c430cd
noncomputable def c735tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c735tlll c735tllr
noncomputable def c735tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc833323cccbf33230f37c3cd0f334fccdff3340332
noncomputable def c735tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcbfcf200fc8f3f2fc3c83cf2ffcc830f23c3c8fcf2
noncomputable def c735tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c735tlrl c735tlrr
noncomputable def c735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c735tll c735tlr
noncomputable def c735trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33bf30e0c33bf0ce00c38330efc038fc0eff038f30e
noncomputable def c735trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c0cfc03ff00c0303fc00c0c030000fc0033c00fcc03
noncomputable def c735trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261326) c735trll c735trlr
noncomputable def c735trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fcccc3f330cc03f3030fc0c33cc0ff3030030c0cc3
noncomputable def c735trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cfcfc3fff0fcc33f330ffcc3f3c0fff03f030fc3c3f
noncomputable def c735trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12351) c735trrl c735trrr
noncomputable def c735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c735trl c735trr
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 6 3 2 0xfcf0fc300), c735t⟩
theorem c735tlll_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tlll.values = true := by
  decide +kernel
theorem c735tllr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tllr.values = true := by
  decide +kernel
theorem c735tll_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c735tlll c735tllr (by decide +kernel) c735tlll_closed c735tllr_closed
theorem c735tlrl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tlrl.values = true := by
  decide +kernel
theorem c735tlrr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tlrr.values = true := by
  decide +kernel
theorem c735tlr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c735tlrl c735tlrr (by decide +kernel) c735tlrl_closed c735tlrr_closed
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c735tll c735tlr (by decide +kernel) c735tll_closed c735tlr_closed
theorem c735trll_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trll.values = true := by
  decide +kernel
theorem c735trlr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trlr.values = true := by
  decide +kernel
theorem c735trl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261326) c735trll c735trlr (by decide +kernel) c735trll_closed c735trlr_closed
theorem c735trrl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trrl.values = true := by
  decide +kernel
theorem c735trrr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trrr.values = true := by
  decide +kernel
theorem c735trr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12351) c735trrl c735trrr (by decide +kernel) c735trrl_closed c735trrr_closed
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c735trl c735trr (by decide +kernel) c735trl_closed c735trr_closed
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 14798951217
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c3c40cd00c0c3003c70cd
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0333fcbff2f3c83f2cfcbc0e
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part195
