import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def c515M : Machine 4 := unpackMachine4 24257508457
noncomputable def c515tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc40f13330fccc0c4ff03030f3000c0c3033c0f0c
noncomputable def c515tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080c23008302cc0b0cd0f3730dcfc700d03373cd
noncomputable def c515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c515tll c515tlr
noncomputable def c515trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f30ccf3333ccc033c0cf3c233083c23f08c33
noncomputable def c515trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03f0fcf3f33fcc33f
noncomputable def c515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c515trl c515trr
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c515t⟩
theorem c515tll_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tll.values = true := by
  decide +kernel
theorem c515tlr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tlr.values = true := by
  decide +kernel
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c515tll c515tlr (by decide +kernel) c515tll_closed c515tlr_closed
theorem c515trl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515trl.values = true := by
  decide +kernel
theorem c515trr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515trr.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c515trl c515trr (by decide +kernel) c515trl_closed c515trr_closed
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 24385508457
noncomputable def c516tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cc0cf03fc033000c303030c3330
noncomputable def c516tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc333f0c033330c3033c0c0c30f0c
noncomputable def c516tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c516tlll c516tllr
noncomputable def c516tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4331ccc40310f333cc3f33031
noncomputable def c516tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3700d0c373f133c7cf10fc400d
noncomputable def c516tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c516tlrl c516tlrr
noncomputable def c516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c516tll c516tlr
noncomputable def c516trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08c02f008002c3343cdcf37002
noncomputable def c516trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30fc03030f0033c0bf02000cc03
noncomputable def c516trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c516trll c516trlr
noncomputable def c516trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03fc0fcfc3f30c3c3cf0ffc3
noncomputable def c516trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c516trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c516trrl c516trrr
noncomputable def c516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c516trl c516trr
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c516t⟩
theorem c516tlll_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tlll.values = true := by
  decide +kernel
theorem c516tllr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tllr.values = true := by
  decide +kernel
theorem c516tll_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c516tlll c516tllr (by decide +kernel) c516tlll_closed c516tllr_closed
theorem c516tlrl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tlrl.values = true := by
  decide +kernel
theorem c516tlrr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tlrr.values = true := by
  decide +kernel
theorem c516tlr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c516tlrl c516tlrr (by decide +kernel) c516tlrl_closed c516tlrr_closed
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c516tll c516tlr (by decide +kernel) c516tll_closed c516tlr_closed
theorem c516trll_closed : every (GhostNGram.checkLocal c516M c516S 1) c516trll.values = true := by
  decide +kernel
theorem c516trlr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516trlr.values = true := by
  decide +kernel
theorem c516trl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c516trll c516trlr (by decide +kernel) c516trll_closed c516trlr_closed
theorem c516trrl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516trrl.values = true := by
  decide +kernel
theorem c516trrr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516trrr.values = true := by
  decide +kernel
theorem c516trr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c516trrl c516trrr (by decide +kernel) c516trrl_closed c516trrr_closed
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c516trl c516trr (by decide +kernel) c516trl_closed c516trr_closed
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 24449508457
noncomputable def c517tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c517tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30dcfc400dc0340f1c0c4331ccc70f1
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c517tll c517tlr
noncomputable def c517trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302c008c020c0b3cd03370cd0f34002
noncomputable def c517trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc300fc0c3000f003300f0c3
noncomputable def c517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c517trl c517trr
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c517t⟩
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tll.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tlr.values = true := by
  decide +kernel
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517trl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517trl.values = true := by
  decide +kernel
theorem c517trr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517trr.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c517trl c517trr (by decide +kernel) c517trl_closed c517trr_closed
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 24577508457
noncomputable def c518tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c518tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f3700d03c70f1cfc730d
noncomputable def c518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c518tll c518tlr
noncomputable def c518trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c303cc0c0030c0b3023c0b003
noncomputable def c518trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cff33f03fc03f330c3c3cf0f03f
noncomputable def c518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c518trl c518trr
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c518t⟩
theorem c518tll_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tll.values = true := by
  decide +kernel
theorem c518tlr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tlr.values = true := by
  decide +kernel
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c518tll c518tlr (by decide +kernel) c518tll_closed c518tlr_closed
theorem c518trl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518trl.values = true := by
  decide +kernel
theorem c518trr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518trr.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c518trl c518trr (by decide +kernel) c518trl_closed c518trr_closed
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 24705508457
noncomputable def c519tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x33ab8075ac0ceae3ad6b00002aa6c40c0000a9b1c533ab8003ac00000a9b0600002800040c00000000600a8280001800000a998600002aa6640c
noncomputable def c519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x544153c99467401c2ea40004cc32810001360ca04054000381503b3582b53005400002812a32382b5300ec8e0ad4c2a33582b5300000003281
noncomputable def c519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3550820915904) c519tll c519tlr
noncomputable def c519trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d9d0eb585d46755ad617519d007585d767401d617519d0eb585d76755ac2ea40544153cb146743ac2ea5d9d0eb0ba946755ac2ea40074153cb1
noncomputable def c519trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54560a9e7001d582a79c0000e0a997000b054d88c000415363b2a335ac15a80ecd6b056a000a01c1488a8c8eb056a03b23ac15a80004153303
noncomputable def c519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2035100112989) c519trl c519trr
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2035009653673) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x56b51d6a01d60a9d6b01d6001c1536560a1c14a9980018000), (unpackWindows 8 3 5 0x76748ce80ec9519001c02a00028000), c519t⟩
theorem c519tll_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tll.values = true := by
  decide +kernel
theorem c519tlr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tlr.values = true := by
  decide +kernel
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3550820915904) c519tll c519tlr (by decide +kernel) c519tll_closed c519tlr_closed
theorem c519trl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519trl.values = true := by
  decide +kernel
theorem c519trr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519trr.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2035100112989) c519trl c519trr (by decide +kernel) c519trl_closed c519trr_closed
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2035009653673) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 24769508457
noncomputable def c520tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c33330cfcc03c30000c03030cc0c33c30
noncomputable def c520tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c43c0c000c73ff00f3c33cf0ccfc0300c
noncomputable def c520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c520tll c520tlr
noncomputable def c520trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34c0cd3333400f100cc4c33133cc400cd
noncomputable def c520trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc0c030030c0f0233f3403020cc083f02
noncomputable def c520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c520trl c520trr
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c520t⟩
theorem c520tll_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tll.values = true := by
  decide +kernel
theorem c520tlr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tlr.values = true := by
  decide +kernel
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c520tll c520tlr (by decide +kernel) c520tll_closed c520tlr_closed
theorem c520trl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trl.values = true := by
  decide +kernel
theorem c520trr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520trr.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c520trl c520trr (by decide +kernel) c520trl_closed c520trr_closed
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 24833508457
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3030fc00030cc083f020300ccfcd00008cccd003c4c0cd30f340302
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 24897508457
noncomputable def c522tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c522tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33730d03373f1ccc40f1c3c700d
noncomputable def c522tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c522tll c522tlr
noncomputable def c522trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303000f003300f302cf34c020c08f02
noncomputable def c522trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccff03f0cfccc33c0c0c3c30c03f
noncomputable def c522tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c522trl c522trr
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c522t⟩
theorem c522tll_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tll.values = true := by
  decide +kernel
theorem c522tlr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tlr.values = true := by
  decide +kernel
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c522tll c522tlr (by decide +kernel) c522tll_closed c522tlr_closed
theorem c522trl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522trl.values = true := by
  decide +kernel
theorem c522trr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522trr.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c522trl c522trr (by decide +kernel) c522trl_closed c522trr_closed
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 25025508457
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030c031ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3030fccfcd0cc083f0230334cccd30cc4cf31003c4c3cd
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 2) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 2) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 25217508457
noncomputable def c524tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c70313330fccccc4ff03030f3000c0c3033c0f0c
noncomputable def c524tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0200cf302f0083023c083cdcf340cdc03730dc334c02
noncomputable def c524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c524tll c524tlr
noncomputable def c524trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff300ff3f3f3cc3f33fcc0f3c3ccf3330cfc33fccccf3
noncomputable def c524trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fcf3f30ffc3ffcfccff
noncomputable def c524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c524trl c524trr
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tll_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tll.values = true := by
  decide +kernel
theorem c524tlr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tlr.values = true := by
  decide +kernel
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c524tll c524tlr (by decide +kernel) c524tll_closed c524tlr_closed
theorem c524trl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524trl.values = true := by
  decide +kernel
theorem c524trr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524trr.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c524trl c524trr (by decide +kernel) c524trl_closed c524trr_closed
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 25345508457
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf303fcc0c03333f0cffc03c0ccf3c33f30cc3c33c30000c33030cccc003f0
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3030fc330230f34cfcd0fc080ff130334cf31330c4c331003c4cccd
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 25409508457
noncomputable def c526tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc330f0cf3c33330000c33030cf0c33f30
noncomputable def c526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4cc3130cc43ccc0c0303c0c0c330c031
noncomputable def c526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c526tll c526tlr
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc00f3000fc33020c0083c020fc08c3cd30334cccd30c3403f130034cc0d33c34cfcd
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c526t⟩
theorem c526tll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tll.values = true := by
  decide +kernel
theorem c526tlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlr.values = true := by
  decide +kernel
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c526tll c526tlr (by decide +kernel) c526tll_closed c526tlr_closed
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 25473508457
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c4c3310f0333ff00c030c031cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3030fc03330330803c203ccccfcd0cc08cccd003c4c0cd30f343f02
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 25537508457
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdcc340cdc3373f1ccc40f1c3c700d
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3c0ccc3303ccf023008302cc08033
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f0fcf3f33fcf03f
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 590628457
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c4cc310c0333ff03ffc03c0cccfc0f0f03f3c33c30000c33030cfcc0f3f0
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c0fc30300c0f0e0000c0f030ccc8cfcd0ff34cccd003c4c0cd0cf343f32
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 1230628457
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff30cf34333203c38c031003c4f0f0000c330300c030c0cd
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 94628457
noncomputable def c531tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc3ae37201d70eb8dc8000c0ae37201d702b8dc8ef5c0ae37211768000aa8015a000eb02e82800018000000000600a828000180000a00010311768003ac0
noncomputable def c531tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca05174000050def7a3ae11b0054000028145d00000a07bde82b846c003a3ae11b000e82b846cea2e0001153a8b8003454077a0ae11b01de8eb846c
noncomputable def c531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112178187720) c531tll c531tlr
noncomputable def c531trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x75001d6f87bd40075be1ef7b5c6fae41d40015be1ef500056f87a8b8075c35003b5c6fae7a8b8015c3545d0000e054000571be99000a01d70d41ded71beb9
noncomputable def c531trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ded712723ef7b5c49c8fbd40eb895e00015c48c0c00ed71272307500ae257bbd402b895eea2e0029a8800280706a2ea2e01c1a881d40eb895e
noncomputable def c531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15436054) c531trl c531trr
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548592661) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x75c02b800ea00540018000), (unpackWindows 10 3 5 0x3bde83bd003bd45fbd403a845d002a00028000), c531t⟩
theorem c531tll_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tll.values = true := by
  decide +kernel
theorem c531tlr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tlr.values = true := by
  decide +kernel
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112178187720) c531tll c531tlr (by decide +kernel) c531tll_closed c531tlr_closed
theorem c531trl_closed : every (GhostNGram.checkLocal c531M c531S 2) c531trl.values = true := by
  decide +kernel
theorem c531trr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531trr.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 2) c531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15436054) c531trl c531trr (by decide +kernel) c531trl_closed c531trr_closed
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 2) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548592661) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 158628457
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4331ccc40313c30ccc3f33031
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c532tll c532tlr
noncomputable def c532trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33343cdcf340cdcfc700dcc370cd
noncomputable def c532trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c30e0ccb3323ccb30e
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532trl.values = true := by
  decide +kernel
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532trr.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 222628457
noncomputable def c533tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c533tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc40f1c3c70313c30ccc3f33331
noncomputable def c533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c533tll c533tlr
noncomputable def c533trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cf34fcd00c8ccdcc340cdc3343cd
noncomputable def c533trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00c30e0ccb3323ccb30e
noncomputable def c533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c533trl c533trr
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c533t⟩
theorem c533tll_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tll.values = true := by
  decide +kernel
theorem c533tlr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tlr.values = true := by
  decide +kernel
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c533tll c533tlr (by decide +kernel) c533tll_closed c533tlr_closed
theorem c533trl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533trl.values = true := by
  decide +kernel
theorem c533trr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533trr.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c533trl c533trr (by decide +kernel) c533trl_closed c533trr_closed
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 414628457
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0303c0c3cfc33ff03ffc0f0f03f3c33c30000c33030cfcc333f0
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c380c030ff3433320fcc8cccd0cf3400f1330c4cf3130334cfcd
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 478628457
noncomputable def c535tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c535tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f1ccc40f1c3c70313330fcc00c4c31
noncomputable def c535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c535tll c535tlr
noncomputable def c535trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320f373cd3f370cdc03730d0334ccd
noncomputable def c535trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cc38003c00cf3230c8332ccc830e
noncomputable def c535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c535trl c535trr
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c535t⟩
theorem c535tll_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tll.values = true := by
  decide +kernel
theorem c535tlr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tlr.values = true := by
  decide +kernel
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c535tll c535tlr (by decide +kernel) c535tll_closed c535tlr_closed
theorem c535trl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535trl.values = true := by
  decide +kernel
theorem c535trr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535trr.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c535trl c535trr (by decide +kernel) c535trl_closed c535trr_closed
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 542628457
noncomputable def c536tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c536tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300d03c70f1cfc70313c30ccc3f33331
noncomputable def c536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c536tll c536tlr
noncomputable def c536trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323f34032c0c83cd03370cd33373cd
noncomputable def c536trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03cc38003c00f00eccc8f32003830e
noncomputable def c536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c536trl c536trr
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c536t⟩
theorem c536tll_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tll.values = true := by
  decide +kernel
theorem c536tlr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tlr.values = true := by
  decide +kernel
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c536tll c536tlr (by decide +kernel) c536tll_closed c536tlr_closed
theorem c536trl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trl.values = true := by
  decide +kernel
theorem c536trr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536trr.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c536trl c536trr (by decide +kernel) c536trl_closed c536trr_closed
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 606628457
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c300c4fff03cfc33ff00c030f0f03f3c33c30000c33030cfcc333f0
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c030ccc83f3203c3833cd33f34c0cd33cc400f1333343fcd
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 734628457
noncomputable def c538tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c538tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c733103c4fcc3030f0c3333031
noncomputable def c538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c538tll c538tlr
noncomputable def c538trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf370cdc03730d0334ccd
noncomputable def c538trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cc30e0ccb3323ccb30e
noncomputable def c538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c538trl c538trr
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c538t⟩
theorem c538tll_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tll.values = true := by
  decide +kernel
theorem c538tlr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tlr.values = true := by
  decide +kernel
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c538tll c538tlr (by decide +kernel) c538tll_closed c538tlr_closed
theorem c538trl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538trl.values = true := by
  decide +kernel
theorem c538trr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538trr.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c538trl c538trr (by decide +kernel) c538trl_closed c538trr_closed
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 798628457
noncomputable def c539t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc330ccc80f0e0cf3400f1303343fcd300c4fff00c030f0f0000c330303cfc03f31
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c539t⟩
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  decide +kernel
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 862628457
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc330fcc80f0e0ff34c0cd0cf343332300c4fff00c030f0f0000c330303cfc000f1
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 1054628457
noncomputable def c541tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cc3c0f330cfcc0ff30cf0c0fc30000c330303c0c33330
noncomputable def c541tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccc300c4300c0f03030cc3cfc33ff0cf3c0fcf0ccfc0fff0
noncomputable def c541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c541tll c541tlr
noncomputable def c541trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd33334c30d33c34c0cd00fc4c00d30cc4cf31003c4cc0d
noncomputable def c541trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0e030cc33320fcc8030e0ff34303230f3433cd33f343c32
noncomputable def c541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c541trl c541trr
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c541t⟩
theorem c541tll_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tll.values = true := by
  decide +kernel
theorem c541tlr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tlr.values = true := by
  decide +kernel
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c541tll c541tlr (by decide +kernel) c541tll_closed c541tlr_closed
theorem c541trl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trl.values = true := by
  decide +kernel
theorem c541trr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541trr.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c541trl c541trr (by decide +kernel) c541trl_closed c541trr_closed
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 1118628457
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0303c0c3cfc33ff03ffc0f0f03f3c33c30000c33030cfcc333f0
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c380c330ff3433320fcc8cccd0cf3400f1330c4cf3130334cfcd
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 1182628457
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0c300c4fff03cfc33ff00c030f0f03f3c33c30000c33030cfcc333f0
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c380c330ccc83f32003c833cd33f34c0cd33cc400f1333343fcd
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 2) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 1246628457
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c4cc310c0333ff03ffc03c0cccfc0f0f03f3c33c30000c33030cfcc0f3f0
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0c330fcc80f0e003cccfcd0ff34cccd003c4c0cd0cf343332
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 126628457
noncomputable def c545tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c545tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc4031c0c43313c30ccc303030ccc30fcc
noncomputable def c545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c545tll c545tlr
noncomputable def c545trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf370cd33343cdc03730dc3c43f1cfc40cd
noncomputable def c545trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3ccf80c3c30cf3230c8332ccc833e
noncomputable def c545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c545trl c545trr
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c545t⟩
theorem c545tll_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tll.values = true := by
  decide +kernel
theorem c545tlr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tlr.values = true := by
  decide +kernel
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c545tll c545tlr (by decide +kernel) c545tll_closed c545tlr_closed
theorem c545trl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545trl.values = true := by
  decide +kernel
theorem c545trr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545trr.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c545trl c545trr (by decide +kernel) c545trl_closed c545trr_closed
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 190628457
noncomputable def c546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd03c70f1cfc70313c30ccc3f33331
noncomputable def c546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c546tll c546tlr
noncomputable def c546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320f373cd3f370cd0c3730d0334ccd
noncomputable def c546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3ccf80c3c30cf3230c8332ccc833e
noncomputable def c546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c546trl c546trr
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c546t⟩
theorem c546tll_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tll.values = true := by
  decide +kernel
theorem c546tlr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tlr.values = true := by
  decide +kernel
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c546tll c546tlr (by decide +kernel) c546tll_closed c546tlr_closed
theorem c546trl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trl.values = true := by
  decide +kernel
theorem c546trr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trr.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c546trl c546trr (by decide +kernel) c546trl_closed c546trr_closed
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 254628457
noncomputable def c547tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c547tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc40f1c3c70313c30ccc3f33331
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c547tll c547tlr
noncomputable def c547trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332cf34fcd30c8ccdcc340cdc3343cd
noncomputable def c547trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30c33e3cc803ec0fb33e
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c547t⟩
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tll.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tlr.values = true := by
  decide +kernel
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547trl.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547trr.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 446628457
noncomputable def c548tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x443e0beb95210f82fae54015a000ef239968003bc82a3e0beb950002800040c000baa99033282800018000000000600a8280001800001aa986039968000ba8
noncomputable def c548tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400054c32818421aaba1f00540000281e6500000a040546aae87c2a21aaba1f3fcc800045c443e3beb95210f8efae54ff32000d1711086aae87c
noncomputable def c548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 725730963028) c548tll c548tlr
noncomputable def c548trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x87f8005f3a51fe0077ce944217d57ee61085f55fb947f8005f3a40028077d35ff3201df4d40545f55f990150000e4579940003915ff32005f4d4a885f55fb9
noncomputable def c548trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x443f7d55dce10fdf5577387f83beab980005f553032a3f7d55dcd1fe02faae687f80beab9800280726a200003beaa5bfcc800a6a2ff3201c9a891fe0efaae6
noncomputable def c548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2335925828841) c548trl c548trr
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3956738622733) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1df40be803b8017beabaa980018000), (unpackWindows 13 3 5 0x421f443e547e1fe23fcff3308411081510e65002a00028000), c548t⟩
theorem c548tll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tll.values = true := by
  decide +kernel
theorem c548tlr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlr.values = true := by
  decide +kernel
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 725730963028) c548tll c548tlr (by decide +kernel) c548tll_closed c548tlr_closed
theorem c548trl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trl.values = true := by
  decide +kernel
theorem c548trr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trr.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2335925828841) c548trl c548trr (by decide +kernel) c548trl_closed c548trr_closed
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3956738622733) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 510628457
noncomputable def c549tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c549tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f13cc40f1c3c43313330fccc0c7331
noncomputable def c549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c549tll c549tlr
noncomputable def c549trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320f373cd3f370cd0c3730d0334ccd
noncomputable def c549trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3ccf80c3c30cf3230c8332ccc833e
noncomputable def c549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c549trl c549trr
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c549t⟩
theorem c549tll_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tll.values = true := by
  decide +kernel
theorem c549tlr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tlr.values = true := by
  decide +kernel
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c549tll c549tlr (by decide +kernel) c549tll_closed c549tlr_closed
theorem c549trl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trl.values = true := by
  decide +kernel
theorem c549trr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trr.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c549trl c549trr (by decide +kernel) c549trl_closed c549trr_closed
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 574628457
noncomputable def c550tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0cf0f3c0f3000c0c30f0c3f30
noncomputable def c550tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c733103c4fcc3030f0c3333031
noncomputable def c550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c550tll c550tlr
noncomputable def c550trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf370cdc03730d0334ccd
noncomputable def c550trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30c33e0ccb3323ccb33e
noncomputable def c550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c550trl c550trr
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c550t⟩
theorem c550tll_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tll.values = true := by
  decide +kernel
theorem c550tlr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tlr.values = true := by
  decide +kernel
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c550tll c550tlr (by decide +kernel) c550tll_closed c550tlr_closed
theorem c550trl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trl.values = true := by
  decide +kernel
theorem c550trr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trr.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c550trl c550trr (by decide +kernel) c550trl_closed c550trr_closed
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 638628457
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c4300c0f0333ff0ccfc0f3f03ffc33cf0cc3c0f0f0cccc00030cc0c33c30cfcc0fcf0
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c0c0300c0c0f3e0ccc83f320000ccfcd30f3433cd30334c33133cc400f1333343fcd
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 766628457
noncomputable def c552tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38eb8d4c01de3ae3530ef782b8d4c000e0ae353007782b8d4c7bde0ae35335768000aa8015a000eb02e82800018000000000600a828000180000a00010335768003ac0
noncomputable def c552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd5d0000e054fab8015c350000000ca07574000050d0150000e055fab800345401500000a05fab80004547bde3ae3530fab80004543eae000d1535740000281
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1028525886796) c552tll c552tlr
noncomputable def c552trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1fab800a6a2000a01c1a880000eb89963bf401d6f85efd0075be13eae0029a88efd0015be17bf40056f85fab8075c35000a01d70d4fab8075c3501f40056f8407d0075be1
noncomputable def c552trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3bdf5c4dfadef7d7137eb00015c4ce0c003d7137eb01df5c4dfac07d0eb89de3bf43ae2778efd02b89de7eae01c1a8807d02b89de7bf40ae2779efd0eb89de
noncomputable def c552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1076829292194) c552trl c552trr
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2176340548661) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x75c02b800ea00540018000), (unpackWindows 13 3 5 0x3dfa3bf403e9fab9f577bde77bc077eae80150001c0028000), c552t⟩
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tll.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tlr.values = true := by
  decide +kernel
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1028525886796) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552trl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trl.values = true := by
  decide +kernel
theorem c552trr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trr.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1076829292194) c552trl c552trr (by decide +kernel) c552trl_closed c552trr_closed
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2176340548661) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 830628457
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31300c4cc310c0333ff03ffc03c0cccfc0f0f03f3c33c30000c33030cfcc0f3f0
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf303cf800f3000f833320fcc80c3e33f34cccd0cf343f0d0c0343c0d303343fcd
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 1086628457
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc333203cf8cccd03fc4c0cd0cf34c0310c03033cc3f3c00030cc0c0f0f000fc000f1
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 1150628457
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf100fc43ccc0c03030cc300c4ff303c3c0f030000c330303ccc0fcf0
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf80cf30f0c8333200cf83ccd0cf34c0cd30c34cf0d0c3343032
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 1214628457
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1300343ccc0c03030cc300c4ff303c3c0f030000c330303ccc0fcf0
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf80cf30ccc803f200cf833cd0c0c830cd33c34c0cd0f3343c32
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 1278628457
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc0ff303cf833cd0ccc80cf3003c4300c300c4f0f0000c330303f3c0c0cd
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 1988457
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32ccc8f32c337cf10334332c3c703103c4c0c00c0c30f030cf1
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 78948457
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcf2f03bf32ccc8f3233cb0cdc3c40cdc0c403030c0c0c03c4332
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 142948457
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c403100c0c303033031
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2f03bf320ccb3323cc8cf2
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 206948457
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40cdc33703100c0c3030300f1
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300333cbcf2f038f32f0c8332cccbf32
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 270948457
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030300f1
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc0e000ccf2ccc8f32fccbcf2
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 398948457
noncomputable def c563tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c330f0cc3f030000c330303c0c00330
noncomputable def c563tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc33330c3cc33300c3ccc3f3300c030330c
noncomputable def c563tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c563tlll c563tllr
noncomputable def c563tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3c7ccf10f3c40cf1003c4c0f1f03c4ccf1
noncomputable def c563tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3334f0cdfc33430cdff3c4c0cdf033730cd
noncomputable def c563tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c563tlrl c563tlrr
noncomputable def c563tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c563tll c563tlr
noncomputable def c563trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc803320ccc8fccdf33343ccdcf337fccd
noncomputable def c563trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c038fcf2ff3cbf0f2fccc830f23c3c83cf2
noncomputable def c563trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c563trll c563trlr
noncomputable def c563trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf330f0cc33330fc0c3c030cc0c30330fc0033cc3bf30e0cc38030e30c3bc30eccc3800c3
noncomputable def c563tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c563trl c563trr
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c563t⟩
theorem c563tlll_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tlll.values = true := by
  decide +kernel
theorem c563tllr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tllr.values = true := by
  decide +kernel
theorem c563tll_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c563tlll c563tllr (by decide +kernel) c563tlll_closed c563tllr_closed
theorem c563tlrl_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tlrl.values = true := by
  decide +kernel
theorem c563tlrr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tlrr.values = true := by
  decide +kernel
theorem c563tlr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c563tlrl c563tlrr (by decide +kernel) c563tlrl_closed c563tlrr_closed
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c563tll c563tlr (by decide +kernel) c563tll_closed c563tlr_closed
theorem c563trll_closed : every (GhostNGram.checkLocal c563M c563S 2) c563trll.values = true := by
  decide +kernel
theorem c563trlr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563trlr.values = true := by
  decide +kernel
theorem c563trl_closed : every (GhostNGram.checkLocal c563M c563S 2) c563trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c563trll c563trlr (by decide +kernel) c563trll_closed c563trlr_closed
theorem c563trr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563trr.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c563trl c563trr (by decide +kernel) c563trl_closed c563trr_closed
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 526948457
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c40cdc33703100c0c3030300f1
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2f03bf320ccb3323cc8cf2
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 718948457
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2f03bf32ccc8f3233cb0cdc3c40cdc0c403030c0c0c03c4332
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 782948457
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3332f334332c334c0d0334ccd03c703130c7c3000c0c3030330f1
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300ccf0efc3b0330c3b00ef03bcf2fcc8cf2003b30e
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 846948457
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c40cdc33703100c0c3030300f1
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfcf2f03bf320ccb3323cc8cf2
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 910948457
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c3c40cdc33703100c0c3030300f1
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cfcf23ccbf3233cbc0e
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 1102948457
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c0c303033031
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333cbcf2f038f32c334332cccbf32
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 1166948457
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfcf2f03bf32ccc8f3233cb0cdc3c40cdc0c403030c0c0c03c4332
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 1310948457
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf13033c0c00c303030c3031
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcf2f038c0f3ccbf32c334332ccc8cf2
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 2590948457
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030300f1
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc0e303ccf2ccc8f32fccbcf2
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 3870948457
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80cdc337032c0c40f100c0c3030330f1
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cbc0e303ff320ccb3323cc8cf2
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 7710948457
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f1c030c0c00c0c300033c0c
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcf2f038c0f3ccbf32c334332ccc8cf2
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 10270948457
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcef20000e08e738000382c9ce0000e0b793800038201500000a04000000328100000000600a828000180000a00010300540003715
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15a002ad3c07d8156cd23ef2002b7680002ad4817000a055a8d805680039ba2b660001438002806e6a2de7600032a8003aad4dc2
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94962562) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x15655a800280018000), (unpackWindows 12 3 5 0xde7603ef3bc9f79015a02a3793e4e739ce001c0028000), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94962562) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 16670948457
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c3c40cdc33703100c0c3030300f1
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0e30fccf2ccc8f32fccbcf2
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 20510948457
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d03370f1c0c40f100370cc3330c0c00c0c300333ccc
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcf2fcc8cf2f038332ccc8c3200cb032f0c8f32
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 23070948457
noncomputable def c578tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc031cf3c0300c0f0333330000c33030cf0c330f0
noncomputable def c578tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f20ccc83f32003c8cccd30cc400f130334c3cd
noncomputable def c578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c578tll c578tlr
noncomputable def c578trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ceff038330efcc3bf00e3f3c8f3f20c0383c0e
noncomputable def c578trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccfcfc3f00cfcf03f0f33bfcce000fc0c3f
noncomputable def c578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c578trl c578trr
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c578t⟩
theorem c578tll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tll.values = true := by
  decide +kernel
theorem c578tlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlr.values = true := by
  decide +kernel
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c578tll c578tlr (by decide +kernel) c578tll_closed c578tlr_closed
theorem c578trl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trl.values = true := by
  decide +kernel
theorem c578trr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trr.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c578trl c578trr (by decide +kernel) c578trl_closed c578trr_closed
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 110948457
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf13033c0c00c303030c3031
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0333cbcf2f0f8f32c334332cccbf32
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 174948457
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fcf2f0fbf32ccc8f3233cb0cdc3c40cdc0c403030c0c0c03c4332
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 238948457
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40cdc33703100c0c3030300f1
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0333cbcf2f0f8f32f0c8332cccbf32
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 302948457
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c3c40cdc33703100c0c3030300f1
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00fcf23ccbf3233cbc3e
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 430948457
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f1c3c7c0c00c0c303033031
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcf2f0fbf320ccb3323cc8cf2
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 494948457
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0320334c0df0370cd00340f1c3c4c0c00c0c30c0c700d
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00cc3e00fb03ef0fbf3233cb332f0c83323ccbcf2
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 558948457
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030300f1
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3ef0f8cf2ccc8f32fccbcf2
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 750948457
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0ccb0cdc3c40cd3337c0cc0c7c3000c0c3030300f1
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf33cfbf3ef0cfc3e0cf8cf23ccbf32f3cb33e
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part144
