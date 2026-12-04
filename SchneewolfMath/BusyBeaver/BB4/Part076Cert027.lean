import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c2707M : Machine 4 := unpackMachine4 8385839487
noncomputable def c2707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0cc0f230cc00f3037c3c00c403c0003c0030f3c0d
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2707t⟩
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  decide +kernel
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 9665839487
noncomputable def c2708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff0cc0f200cc00f30340310037c000000c0030f3c0d
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2708t⟩
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  decide +kernel
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 21185839487
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc00c40fc3cf3f3c33f3cc030f3f000003c000303c3c
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ff3cc03ff0fc0f2f0ccf0d3037c0dfc37f33
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 22465839487
noncomputable def c2710tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c2710tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc34c0df0340f1fcf0cfc00c400d
noncomputable def c2710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2710tll c2710tlr
noncomputable def c2710trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3f200cfccdfc340cd33340f2
noncomputable def c2710trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ffccfcf300ffc3f
noncomputable def c2710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2710trl c2710trr
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2710t⟩
theorem c2710tll_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tll.values = true := by
  decide +kernel
theorem c2710tlr_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tlr.values = true := by
  decide +kernel
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2710tll c2710tlr (by decide +kernel) c2710tll_closed c2710tlr_closed
theorem c2710trl_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710trl.values = true := by
  decide +kernel
theorem c2710trr_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710trr.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2710trl c2710trr (by decide +kernel) c2710trl_closed c2710trr_closed
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 725063487
noncomputable def c2711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf3c3c0003c0030f033c
noncomputable def c2711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cccce30f7c3d03cbcce
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2711t⟩
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tl.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tr.values = true := by
  decide +kernel
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 760263487
noncomputable def c2712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfef3fbffd0ff4ffd03c8cfd30f7c3d00c4000f000c3cf0c7cfd
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2712t⟩
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  decide +kernel
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 3265895487
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cfcf3f3c3c0003c0030f00fc
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303ccf230f7c3d03cbcf2
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 4545895487
noncomputable def c2714tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03c0c0f3303c3f3003cc0cf303fcc0fc30330c03c303f0000000330000c3000cc0
noncomputable def c2714tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3f00031cf3f3ccfc0f3f0fcfc033f0f0fcfc3f030fccccf3f33ccc3f0ccfc
noncomputable def c2714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2714tll c2714tlr
noncomputable def c2714trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f2003c8c0f2fccf7333d3ccf7c032f0cf4033d30cf4f03d300f7c03dfc0f4333d
noncomputable def c2714trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f0cc3cf00ffc03f330f3f3ccf0f3fc3ccf033333cbccf2fc0cffcf3
noncomputable def c2714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2714trl c2714trr
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2714t⟩
theorem c2714tll_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714tll.values = true := by
  decide +kernel
theorem c2714tlr_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714tlr.values = true := by
  decide +kernel
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2714tll c2714tlr (by decide +kernel) c2714tll_closed c2714tlr_closed
theorem c2714trl_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714trl.values = true := by
  decide +kernel
theorem c2714trr_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714trr.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2714trl c2714trr (by decide +kernel) c2714trl_closed c2714trr_closed
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 5825895487
noncomputable def c2715tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03c0c0f3303c3f3003cc0cf303fcc0fc30330c03c303f0000000330000c3000cc0
noncomputable def c2715tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3f00031cf3f3ccfc0f3f0fcfc033f0f0fcfc3f030fccccf3f33ccc3f0ccfc
noncomputable def c2715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2715tll c2715tlr
noncomputable def c2715trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf033033cbc033fccf7333d3ccf400f2f0cf4033d30cf4f03d300f7c03dfc0f4333d
noncomputable def c2715trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f0cc3cf00ffc03f330f3f3ccccf3f33ccf0f3303cfc0f3fc3cffcf3
noncomputable def c2715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c2715trl c2715trr
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2715t⟩
theorem c2715tll_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715tll.values = true := by
  decide +kernel
theorem c2715tlr_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715tlr.values = true := by
  decide +kernel
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2715tll c2715tlr (by decide +kernel) c2715tll_closed c2715tlr_closed
theorem c2715trl_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715trl.values = true := by
  decide +kernel
theorem c2715trr_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715trr.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c2715trl c2715trr (by decide +kernel) c2715trl_closed c2715trr_closed
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 8385895487
noncomputable def c2716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303c0f230f7c3d30cfcfc03f0cfc30f0000f00003cf0f0031
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2716t⟩
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  decide +kernel
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 9665895487
noncomputable def c2717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfc00c40fc3cf3f3c33f3cc030f3f000003c000303c3c
noncomputable def c2717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3cc0ffccfcf3f03ff3d03cbc3d00f4c3d3cf7c33
noncomputable def c2717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2717tl c2717tr
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2717t⟩
theorem c2717tl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tl.values = true := by
  decide +kernel
theorem c2717tr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tr.values = true := by
  decide +kernel
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2717tl c2717tr (by decide +kernel) c2717tl_closed c2717tr_closed
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 12225895487
noncomputable def c2718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3133f3cfcfcf3c3c3cf00fcf303f000303c000000c003c00c3c
noncomputable def c2718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ff03cf0f003ff33f3ccc0f00cff3d03cbc3d00f4c3d3cf7c33
noncomputable def c2718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2718tl c2718tr
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2718t⟩
theorem c2718tl_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tl.values = true := by
  decide +kernel
theorem c2718tr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tr.values = true := by
  decide +kernel
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2718tl c2718tr (by decide +kernel) c2718tl_closed c2718tr_closed
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 14785895487
noncomputable def c2719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0f230f7c3df0cccfcf3f0c3c0003c0003f0031
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2719t⟩
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  decide +kernel
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 17345895487
noncomputable def c2720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f03cbc3df0cbc3300c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2720t⟩
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  decide +kernel
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 18625895487
noncomputable def c2721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0f230f7c3df0cccfcf3f0c3c0003c0003f0031
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2721t⟩
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  decide +kernel
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 21185895487
noncomputable def c2722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0f230f7c3df0cccfcf3f0c3c0003c0003f0031
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2722t⟩
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  decide +kernel
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 22465895487
noncomputable def c2723tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3003c00003c00fc03fc0
noncomputable def c2723tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00c433130f4ffc33f3cfc0ff3ffc
noncomputable def c2723tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2723tll c2723tlr
noncomputable def c2723trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccfffd03cbc33f3f43fdfcf40fd33f4ffd
noncomputable def c2723trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c2723tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2723trl c2723trr
noncomputable def c2723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2723tl c2723tr
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2723t⟩
theorem c2723tll_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tll.values = true := by
  decide +kernel
theorem c2723tlr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tlr.values = true := by
  decide +kernel
theorem c2723tl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2723tll c2723tlr (by decide +kernel) c2723tll_closed c2723tlr_closed
theorem c2723trl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723trl.values = true := by
  decide +kernel
theorem c2723trr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723trr.values = true := by
  decide +kernel
theorem c2723tr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2723trl c2723trr (by decide +kernel) c2723trl_closed c2723trr_closed
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2723tl c2723tr (by decide +kernel) c2723tl_closed c2723tr_closed
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 25025895487
noncomputable def c2724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4ffc00c4c3d03f0cfc0003c0030f3cfc
noncomputable def c2724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c2724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2724tl c2724tr
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2724t⟩
theorem c2724tl_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tl.values = true := by
  decide +kernel
theorem c2724tr_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724tr.values = true := by
  decide +kernel
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2724tl c2724tr (by decide +kernel) c2724tl_closed c2724tr_closed
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 8385903487
noncomputable def c2725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d00c4ffcfff03f133f0f3cfcf0c3c0003c00f0f3cfc
noncomputable def c2725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fff3f0cfcf3f03fffd03c83fd33f7cfd3ff43f2
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2725t⟩
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tl.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tr.values = true := by
  decide +kernel
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 9665903487
noncomputable def c2726tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cc00003c00fc03fc0
noncomputable def c2726tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f43f130f7ffc33f3cfc3ff0031
noncomputable def c2726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2726tll c2726tlr
noncomputable def c2726trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8ffdfff7cfdfcf40fd33f43fd
noncomputable def c2726trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff3f0cff33f3cfc0f
noncomputable def c2726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2726trl c2726trr
noncomputable def c2726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2726tl c2726tr
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2726t⟩
theorem c2726tll_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tll.values = true := by
  decide +kernel
theorem c2726tlr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tlr.values = true := by
  decide +kernel
theorem c2726tl_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2726tll c2726tlr (by decide +kernel) c2726tll_closed c2726tlr_closed
theorem c2726trl_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726trl.values = true := by
  decide +kernel
theorem c2726trr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726trr.values = true := by
  decide +kernel
theorem c2726tr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2726trl c2726trr (by decide +kernel) c2726trl_closed c2726trr_closed
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2726tl c2726tr (by decide +kernel) c2726tl_closed c2726tr_closed
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 12225903487
noncomputable def c2727tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf3fc030f3c3c3c03f000000c00f003cc0
noncomputable def c2727tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f43f100f4c3dfff003133f3cfc3ff00f1
noncomputable def c2727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2727tll c2727tlr
noncomputable def c2727trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffd03c83f2f3f43fdfcf40fd33f4ffd
noncomputable def c2727trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0ffccfcf3ffcfc0f
noncomputable def c2727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2727trl c2727trr
noncomputable def c2727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2727tl c2727tr
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2727t⟩
theorem c2727tll_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tll.values = true := by
  decide +kernel
theorem c2727tlr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tlr.values = true := by
  decide +kernel
theorem c2727tl_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2727tll c2727tlr (by decide +kernel) c2727tll_closed c2727tlr_closed
theorem c2727trl_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727trl.values = true := by
  decide +kernel
theorem c2727trr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727trr.values = true := by
  decide +kernel
theorem c2727tr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2727trl c2727trr (by decide +kernel) c2727trl_closed c2727trr_closed
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2727tl c2727tr (by decide +kernel) c2727tl_closed c2727tr_closed
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 14785903487
noncomputable def c2728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00310fc4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c2728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3f2f0cfc3f3ff7ffd33f7cfd0ff40f2
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2728t⟩
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tl.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tr.values = true := by
  decide +kernel
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 16065903487
noncomputable def c2729tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fd00ff430fd3c0f7f03d3c3f43ffc000c4303c00003f0000cff00ff1
noncomputable def c2729tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff03fc8f0333c3fcfffdffff40ffd3cff7f3fd0fff400f2
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2729t⟩
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tl.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tr.values = true := by
  decide +kernel
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 18625903487
noncomputable def c2730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f130f7c3d33f0ffc0003c0030f0031
noncomputable def c2730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfffff40f2f3f43fd3ff43f2
noncomputable def c2730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2730tl c2730tr
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2730t⟩
theorem c2730tl_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tl.values = true := by
  decide +kernel
theorem c2730tr_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tr.values = true := by
  decide +kernel
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2730tl c2730tr (by decide +kernel) c2730tl_closed c2730tr_closed
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 21185903487
noncomputable def c2731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7ffc00c43f133f3cfc0003c0030f0ffc
noncomputable def c2731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3f2f0cfc3f3ff7ffd33f7cfd0ff40f2
noncomputable def c2731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2731tl c2731tr
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2731t⟩
theorem c2731tl_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731tl.values = true := by
  decide +kernel
theorem c2731tr_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731tr.values = true := by
  decide +kernel
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2731tl c2731tr (by decide +kernel) c2731tl_closed c2731tr_closed
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 22465903487
noncomputable def c2732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f130f7c3d33f0ffc0003c0030f0031
noncomputable def c2732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfffff40f2f3f43fd3ff43f2
noncomputable def c2732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2732tl c2732tr
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2732t⟩
theorem c2732tl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tl.values = true := by
  decide +kernel
theorem c2732tr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tr.values = true := by
  decide +kernel
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2732tl c2732tr (by decide +kernel) c2732tl_closed c2732tr_closed
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 25025903487
noncomputable def c2733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f4ffc00c4c3c0003c0033f03f1
noncomputable def c2733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc330fcc0f23ff7ffd0fcbc3f
noncomputable def c2733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2733tl c2733tr
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2733t⟩
theorem c2733tl_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tl.values = true := by
  decide +kernel
theorem c2733tr_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tr.values = true := by
  decide +kernel
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2733tl c2733tr (by decide +kernel) c2733tl_closed c2733tr_closed
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 725111487
noncomputable def c2734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c00c7c3c0cf0f3cfc03cc00003c000c00c3c
noncomputable def c2734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfccef0cff3303c80cef0f4f3dfcf4cce
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2734t⟩
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tl.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tr.values = true := by
  decide +kernel
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 728311487
noncomputable def c2735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33130f4f3cfcf0031f300c3c0003c00fc03c3c
noncomputable def c2735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfccef0cff3303c80ce0cf4f3dfcf4cce
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2735t⟩
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tl.values = true := by
  decide +kernel
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tr.values = true := by
  decide +kernel
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 731511487
noncomputable def c2736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf4c3df0f40313cf3f3c00f4c3c3303cc03c000003003c00fc03c3c
noncomputable def c2736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc33fcccccefc380cef33830e303bc0e03cbf3d00c83320038f0e
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2736t⟩
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tl.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tr.values = true := by
  decide +kernel
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 8385919487
noncomputable def c2737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c00c7c3c0cf0f3cfc03cc00003c000c00c3c
noncomputable def c2737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccf3f3cc0cf03cbc33f0f4f3dfcf7f33
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2737t⟩
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tl.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tr.values = true := by
  decide +kernel
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 9665919487
noncomputable def c2738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33130f4f3cfcf0031f300c3c0003c00fc03c3c
noncomputable def c2738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c0f3f3cc0cf03cbc330cf4f3dfcf7f33
noncomputable def c2738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2738tl c2738tr
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2738t⟩
theorem c2738tl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tl.values = true := by
  decide +kernel
theorem c2738tr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tr.values = true := by
  decide +kernel
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2738tl c2738tr (by decide +kernel) c2738tl_closed c2738tr_closed
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 21185919487
noncomputable def c2739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc4ffcfff3cfcfcf0cfc0ff3c3cff00c3cf300000f003f000f00f3c
noncomputable def c2739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0fff0fff3f33ffcf3f0cff33fcf4c3df0f4f3d03cbff3
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2739t⟩
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tl.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tr.values = true := by
  decide +kernel
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 22465919487
noncomputable def c2740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd30f7c3d33f4ffc00c4c3c0003c0033f03f1
noncomputable def c2740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f3f0fc3f2fff40f2f0cc0ff
noncomputable def c2740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2740tl c2740tr
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2740t⟩
theorem c2740tl_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tl.values = true := by
  decide +kernel
theorem c2740tr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tr.values = true := by
  decide +kernel
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2740tl c2740tr (by decide +kernel) c2740tl_closed c2740tr_closed
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 779439487
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc80f2f0c400dc034031c0c4c3c0000c00f0f0c31
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f338033c0cc0cec33800e33cbcf2c038cce
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 779495487
noncomputable def c2742tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x82662adb3a5fa800003829ea0000aa7400000022817ea0000aa740778ab6ce93bd60000a0533d0055b406412000a75000380027940000000040350380001003bf40156d013358000281
noncomputable def c2742tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x77800058b8266000162c0760ab68663b2001553692c800554da82582ada19a0998005d2e000f5b658f933d000081600000114e08efd000081601de00174b9904d6d964e
noncomputable def c2742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2725156750210) c2742tl c2742tr
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x156c01540010000), (unpackWindows 13 3 5 0x267a3bf504ce7a83f504b207640077c12c01d8c8240038000), c2742t⟩
theorem c2742tl_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742tl.values = true := by
  decide +kernel
theorem c2742tr_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742tr.values = true := by
  decide +kernel
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2725156750210) c2742tl c2742tr (by decide +kernel) c2742tl_closed c2742tr_closed
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 788975487
noncomputable def c2743tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c7f33c000c4f03100cf0333c00003c0000c0f0f33c
noncomputable def c2743tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f33c0cc30f33c3ccf0cefc03400f20c33bf0ce
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2743t⟩
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743tl.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743tr.values = true := by
  decide +kernel
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 2) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 788983487
noncomputable def c2744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31fcf0031c0c433c0000c3cf0f0f3c
noncomputable def c2744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cccce03c8cf2f3cbcce
noncomputable def c2744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2744tl c2744tr
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2744t⟩
theorem c2744tl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tl.values = true := by
  decide +kernel
theorem c2744tr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tr.values = true := by
  decide +kernel
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2744tl c2744tr (by decide +kernel) c2744tl_closed c2744tr_closed
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 788991487
noncomputable def c2745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c400dfcf0031c0c433cccf0c3c0000c00f0f0f3c
noncomputable def c2745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3333bccef0cf0f233cb032f03403203cbcf2
noncomputable def c2745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2745tl c2745tr
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2745t⟩
theorem c2745tl_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tl.values = true := by
  decide +kernel
theorem c2745tr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tr.values = true := by
  decide +kernel
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2745tl c2745tr (by decide +kernel) c2745tl_closed c2745tr_closed
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 789015487
noncomputable def c2746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3333bc0d03cbcce00c4f3cfcf3c3c0000c3c0cf3c31
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2746t⟩
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  decide +kernel
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 789023487
noncomputable def c2747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccccef0340f2f33800d00c7c313cf000030f033cfcf0c0d
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2747t⟩
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  decide +kernel
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 789031487
noncomputable def c2748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c00c7c3c000003c30f033c
noncomputable def c2748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333cccce03c8c0ef03bcce
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2748t⟩
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  decide +kernel
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 789055487
noncomputable def c2749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccccef0f40f2f33bc31fcf00310cf0000f000c3c3cf0c3d
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2749t⟩
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  decide +kernel
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 789063487
noncomputable def c2750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f3380f2333bc33f0c7f3c00c433c0000c3c3cf3c3d
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2750t⟩
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  decide +kernel
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 789071487
noncomputable def c2751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c7f3c00c433c0003c0030f0f3c
noncomputable def c2751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccccef0f7c3203cbcce
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2751t⟩
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tl.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tr.values = true := by
  decide +kernel
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 789079487
noncomputable def c2752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f3380f2333bc33f0c7f3c00c433c0000c3c3cf3c3d
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2752t⟩
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  decide +kernel
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 789111487
noncomputable def c2753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f3380f2333bc33f0c7f3c00c433c0000c3c3cf3c3d
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2753t⟩
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  decide +kernel
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 792175487
noncomputable def c2754tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33000cc033300c0c000003c00000303c0c0
noncomputable def c2754tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc433313ccc7f0310ccf000313c0c40331
noncomputable def c2754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c2754tll c2754tlr
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3ccf0333c3ccfcce033383cceff338f0ce033c830cefcc34030d0cc34f30d003cbf0ce
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2754t⟩
theorem c2754tll_closed : every (GhostNGram.checkLocal c2754M c2754S 2) c2754tll.values = true := by
  decide +kernel
theorem c2754tlr_closed : every (GhostNGram.checkLocal c2754M c2754S 2) c2754tlr.values = true := by
  decide +kernel
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 2) c2754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c2754tll c2754tlr (by decide +kernel) c2754tll_closed c2754tlr_closed
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 2) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 2) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 792191487
noncomputable def c2755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc37c310c340310000c3cf0f3031
noncomputable def c2755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccccef338cf2fc340f2c3cbcf2
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2755t⟩
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tl.values = true := by
  decide +kernel
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tr.values = true := by
  decide +kernel
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 792199487
noncomputable def c2756tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4f33cfccf0333c00000303ccc0f3333c
noncomputable def c2756tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc7c3310ccc70331cc0c7f03100cc4c331
noncomputable def c2756tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c2756tlll c2756tllr
noncomputable def c2756tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03cb00f2303cbf30dccc34f30d003cbc30dc0c34c30dfc037f3310c037300d00c34330d
noncomputable def c2756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c2756tll c2756tlr
noncomputable def c2756trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30338fcf2ff3c83cf2c33c8ccf2f33cb3cf2
noncomputable def c2756trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf33bccce0f33b0cce3c33bf0ce03338ccce
noncomputable def c2756trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c2756trll c2756trlr
noncomputable def c2756trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3cfccf33f3cf0cf3fc3cc0cf3333cfc0f3c03ccc0f33c0cffcce300cfc033003ccf0f3
noncomputable def c2756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c2756trl c2756trr
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2756t⟩
theorem c2756tlll_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756tlll.values = true := by
  decide +kernel
theorem c2756tllr_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756tllr.values = true := by
  decide +kernel
theorem c2756tll_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c2756tlll c2756tllr (by decide +kernel) c2756tlll_closed c2756tllr_closed
theorem c2756tlr_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756tlr.values = true := by
  decide +kernel
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c2756tll c2756tlr (by decide +kernel) c2756tll_closed c2756tlr_closed
theorem c2756trll_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756trll.values = true := by
  decide +kernel
theorem c2756trlr_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756trlr.values = true := by
  decide +kernel
theorem c2756trl_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c2756trll c2756trlr (by decide +kernel) c2756trll_closed c2756trlr_closed
theorem c2756trr_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756trr.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c2756trl c2756trr (by decide +kernel) c2756trl_closed c2756trr_closed
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 792215487
noncomputable def c2757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc34f0dffc7f31f3c7c0d00c4f3cfcf0c3c000003cf0f3c31
noncomputable def c2757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffccf3330cfc33fccfcce3f380f2f337fcd333bfce
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2757t⟩
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tl.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tr.values = true := by
  decide +kernel
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 792223487
noncomputable def c2758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03430dffc400d3037c31fcc4f3c0000c3c00c7cf1
noncomputable def c2758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff3ff3bc33fcccccef33bfcdfc37ccd03c8fce
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2758t⟩
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tl.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tr.values = true := by
  decide +kernel
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 792231487
noncomputable def c2759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3430d3c34c0dffc400df037f3100c7c3130f00003000f003cf3cf1
noncomputable def c2759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cffcef338fcef0cff0ef038f0e003bfcd00c80f23038cce
noncomputable def c2759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2759tl c2759tr
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2759t⟩
theorem c2759tl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tl.values = true := by
  decide +kernel
theorem c2759tr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tr.values = true := by
  decide +kernel
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2759tl c2759tr (by decide +kernel) c2759tl_closed c2759tr_closed
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 792255487
noncomputable def c2760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccef0cc0f23cf7f3d3338031f0c7cc00000cc030f033d
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2760t⟩
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  decide +kernel
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 792263487
noncomputable def c2761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf4ff133c7cf1ffc7c310cc4f3c0000c3c00c7f31
noncomputable def c2761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc333f3bfcefcccccef33bffdfcf7cfd03c83ce
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2761t⟩
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tl.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tr.values = true := by
  decide +kernel
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 792271487
noncomputable def c2762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33bc33f3c80f233c8cce3cf7c310cf7c3c0000c3c00c7f3d
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2762t⟩
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  decide +kernel
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 792279487
noncomputable def c2763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3f3380f2333bc333cf7c3d0cf40310000c3cf0c7f3d
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2763t⟩
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  decide +kernel
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 792311487
noncomputable def c2764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf4f3df3c7ff1f0f7c310cc4f3c0000c3c00c7f31
noncomputable def c2764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff3ff3bc33fcccccef3380f2f3f7ffd0338fce
noncomputable def c2764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2764tl c2764tr
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2764t⟩
theorem c2764tl_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tl.values = true := by
  decide +kernel
theorem c2764tr_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tr.values = true := by
  decide +kernel
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2764tl c2764tr (by decide +kernel) c2764tl_closed c2764tr_closed
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 795375487
noncomputable def c2765tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c7f3f1ffcc7fc31fccc7f0f1000c4303c0f0f00c000000030000f003f031
noncomputable def c2765tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccccff333c0ccf3ce3ff38fc333c338330e0fc3800f200034003203038fcce
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2765t⟩
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tl.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tr.values = true := by
  decide +kernel
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 795383487
noncomputable def c2766tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c7f3f1ffcc7fc31fccc7f0f1fc0c43c3c000c43c000000030000c0f00c31
noncomputable def c2766tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccccff333c0ccf3ce3ff38fc333c338330e0fc3800f200034003203038fcce
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2766t⟩
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tl.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tr.values = true := by
  decide +kernel
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 795391487
noncomputable def c2767tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c520000a04149974ec58a5265d3b1629458005c68051602eb0e294580bac38000000004029458000894000e000a250003974ec58
noncomputable def c2767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14a69d8a4d05285d628b694a1758a2d0029a76293694a00b8a2d00000008a0400069d8a1d052802e28b400a1758a2d
noncomputable def c2767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036831949441) c2767tll c2767tlr
noncomputable def c2767trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x29a75a7480788005d36000e02e9d1a94580ba746a2e2001749814a174eb2e00000114e0800069d638200005d3ac7a94a174eb2e
noncomputable def c2767trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78800068b052802e978a94a00ba5e2a2e2000120c14a174e5e2a529a75a74a94a00055e200285d3978a94a174e5e2
noncomputable def c2767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88694680018) c2767trl c2767trr
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837473757773) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xba2e9c00140010000), (unpackWindows 8 3 5 0xa5280a5000a517101e34a2c0038000), c2767t⟩
theorem c2767tll_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tll.values = true := by
  decide +kernel
theorem c2767tlr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tlr.values = true := by
  decide +kernel
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036831949441) c2767tll c2767tlr (by decide +kernel) c2767tll_closed c2767tlr_closed
theorem c2767trl_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767trl.values = true := by
  decide +kernel
theorem c2767trr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767trr.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88694680018) c2767trl c2767trr (by decide +kernel) c2767trl_closed c2767trr_closed
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837473757773) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 795399487
noncomputable def c2768tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a057048000281ec120000a04ef58000281a2e600171e21d98005c78000000004000038002794000e5f3316000997dbc78
noncomputable def c2768tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x51602fa1b7b4580b8a4d5c3a02e29340007b78a4d051602fb6c414580b8a4ded16000205570e80008150001e66287574580b8a4d
noncomputable def c2768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599204231189) c2768tll c2768tlr
noncomputable def c2768trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xed1602fa70800380be63e051602fa70974580be9c287600017c980778005f2e0001e658e0800017ccb1ea2e00017c9800a17dbf2e
noncomputable def c2768trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28b80005efb8768001578c00a17cc5e300285f6d78c077800058b0001edfa74a8b800004838760000120e8ba00055e3
noncomputable def c2768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1584441059778) c2768trl c2768trr
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x5f17db2f9800140010000), (unpackWindows 12 3 5 0x5c3b0ed28ba0014876145c0077f68b5d160a2c0038000), c2768t⟩
theorem c2768tll_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tll.values = true := by
  decide +kernel
theorem c2768tlr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tlr.values = true := by
  decide +kernel
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599204231189) c2768tll c2768tlr (by decide +kernel) c2768tll_closed c2768tlr_closed
theorem c2768trl_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768trl.values = true := by
  decide +kernel
theorem c2768trr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768trr.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1584441059778) c2768trl c2768trr (by decide +kernel) c2768trl_closed c2768trr_closed
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 795415487
noncomputable def c2769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf337c0dfc37ff1fcc7cf100340313cf3f3c30f00003000f00f0f3c31
noncomputable def c2769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cffcef338fcef0cff0e0c38f0e303803203c800ef038cce
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2769t⟩
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tl.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tr.values = true := by
  decide +kernel
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 795423487
noncomputable def c2770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf334f0dfc34c0dffc400df037f3100c7c3130f00003000f003cf3cf1
noncomputable def c2770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cffcef338fcef0cff0e0c38f0e303803203c800ef038cce
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2770t⟩
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tl.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tr.values = true := by
  decide +kernel
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 795439487
noncomputable def c2771tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c43c3c000c430310c3003cc00000030000f000303c
noncomputable def c2771tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff1fc3c7fcf1fcfc43f31ff0c43331fccc7ff31
noncomputable def c2771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c2771tll c2771tlr
noncomputable def c2771trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ce0cc383f0e0033800f200c34003200cc80c0e
noncomputable def c2771trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff33030ccfc333cccc00333f338f3ce3ff38f033
noncomputable def c2771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c2771trl c2771trr
noncomputable def c2771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c2771tl c2771tr
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2771t⟩
theorem c2771tll_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tll.values = true := by
  decide +kernel
theorem c2771tlr_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tlr.values = true := by
  decide +kernel
theorem c2771tl_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c2771tll c2771tlr (by decide +kernel) c2771tll_closed c2771tlr_closed
theorem c2771trl_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771trl.values = true := by
  decide +kernel
theorem c2771trr_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771trr.values = true := by
  decide +kernel
theorem c2771tr_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c2771trl c2771trr (by decide +kernel) c2771trl_closed c2771trr_closed
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c2771tl c2771tr (by decide +kernel) c2771tl_closed c2771tr_closed
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 795471487
noncomputable def c2772tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x557694b120155ca52c48ad57294b120003da52c48055602eb0e2b5580bac3800000000402b558000894000e000a250003ca52c48
noncomputable def c2772tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c5a0000a06b55974ec58ad5600171a171480002810557a75b122b55e9d6c48000eeb4b120155bad2c48ad56eb4b120003974ec58
noncomputable def c2772tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2977983441992) c2772tlll c2772tllr
noncomputable def c2772tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad6b2962ab6b5ae9d8aad002b2962ab415aca58aad056a02e2ab6b5a80b8aad0001a762a740004a58a9d00016962a7415ae9d8aad
noncomputable def c2772tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45382002a5d62ab415a9758aadad6a5d62ab415abad8aad056b6962ab6b5ada58aad002aeb62ab6b5abad8aad
noncomputable def c2772tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2913307309) c2772tlrl c2772tlrr
noncomputable def c2772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c2772tll c2772tlr
noncomputable def c2772trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1294a5580788005d36000e02e9d1ab5580ba746aae2001749815a974eb2e00016948e0800069d638200005d3ac7ab5a974eb2e
noncomputable def c2772trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad6aeb4a5580003ad2956002aeb4a55815abad2956002b694a55815ada52956056b294a55ab5aca529560001694a55ab5ada52956
noncomputable def c2772trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2896505174) c2772trll c2772trlr
noncomputable def c2772trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x56b694978815aca525e2ad6b294978800ada525e2002a5d3978ab5a974e5e2056ba75a55ab5ae9d6956ad6a001578800aca525e2
noncomputable def c2772trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78800068b056a02e978ab5a80ba5e2aae2000120c15ae9d65e2002aeb4978815abad25e2ad6aeb4978ab5ae9d65e2
noncomputable def c2772trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979325617634) c2772trrl c2772trrr
noncomputable def c2772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2929551702) c2772trl c2772trr
noncomputable def c2772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77931394) c2772tl c2772tr
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xbad3aceb4ad294a522e9c00140010000), (unpackWindows 8 3 5 0xad6a0ad400ad57101e35aac0038000), c2772t⟩
theorem c2772tlll_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tlll.values = true := by
  decide +kernel
theorem c2772tllr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tllr.values = true := by
  decide +kernel
theorem c2772tll_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2977983441992) c2772tlll c2772tllr (by decide +kernel) c2772tlll_closed c2772tllr_closed
theorem c2772tlrl_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tlrl.values = true := by
  decide +kernel
theorem c2772tlrr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tlrr.values = true := by
  decide +kernel
theorem c2772tlr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2913307309) c2772tlrl c2772tlrr (by decide +kernel) c2772tlrl_closed c2772tlrr_closed
theorem c2772tl_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c2772tll c2772tlr (by decide +kernel) c2772tll_closed c2772tlr_closed
theorem c2772trll_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772trll.values = true := by
  decide +kernel
theorem c2772trlr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772trlr.values = true := by
  decide +kernel
theorem c2772trl_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2896505174) c2772trll c2772trlr (by decide +kernel) c2772trll_closed c2772trlr_closed
theorem c2772trrl_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772trrl.values = true := by
  decide +kernel
theorem c2772trrr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772trrr.values = true := by
  decide +kernel
theorem c2772trr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979325617634) c2772trrl c2772trrr (by decide +kernel) c2772trrl_closed c2772trrr_closed
theorem c2772tr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2929551702) c2772trl c2772trr (by decide +kernel) c2772trl_closed c2772trr_closed
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77931394) c2772tl c2772tr (by decide +kernel) c2772tl_closed c2772tr_closed
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 795479487
noncomputable def c2773tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c7fc31000c4f031fc0c43f000c0f03c000000030000cc003c3c
noncomputable def c2773tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc4003d3cfc7f3f13ffc7f0f13f3c7ff31fccc4ff313c3c7fcf1
noncomputable def c2773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c2773tll c2773tlr
noncomputable def c2773trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf338fcce0fc3830ce3c338030e0cc3800f2000c80c32030380f0e
noncomputable def c2773trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f333fcccfc330ccccf3330c0ccf0333cf383fce3ff383c33
noncomputable def c2773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c2773trl c2773trr
noncomputable def c2773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c2773tl c2773tr
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2773t⟩
theorem c2773tll_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tll.values = true := by
  decide +kernel
theorem c2773tlr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tlr.values = true := by
  decide +kernel
theorem c2773tl_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c2773tll c2773tlr (by decide +kernel) c2773tll_closed c2773tlr_closed
theorem c2773trl_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773trl.values = true := by
  decide +kernel
theorem c2773trr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773trr.values = true := by
  decide +kernel
theorem c2773tr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c2773trl c2773trr (by decide +kernel) c2773trl_closed c2773trr_closed
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c2773tl c2773tr (by decide +kernel) c2773tl_closed c2773tr_closed
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 795511487
noncomputable def c2774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffdfcf7cfd00f7cf1ffc7c3df0c4f3c00c4f000000c0030f3f31
noncomputable def c2774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3ff3bcce3f3bc33fc3830e3c38c0e03c800ef038cce
noncomputable def c2774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2774tl c2774tr
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2774t⟩
theorem c2774tl_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tl.values = true := by
  decide +kernel
theorem c2774tr_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774tr.values = true := by
  decide +kernel
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2774tl c2774tr (by decide +kernel) c2774tl_closed c2774tr_closed
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 2078567487
noncomputable def c2775tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc433310c3c43cf10c0f0003100000c0c033303f031
noncomputable def c2775tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3c0cc033303ccc03ce003c8f0ce033380fce
noncomputable def c2775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2775tl c2775tr
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2775t⟩
theorem c2775tl_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775tl.values = true := by
  decide +kernel
theorem c2775tr_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775tr.values = true := by
  decide +kernel
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2775tl c2775tr (by decide +kernel) c2775tl_closed c2775tr_closed
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 3358567487
noncomputable def c2776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103cb031f0c40f133f3cfc0000c3cf0f0031
noncomputable def c2776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc33f03c30fffc8ccef3c83f23fcbcce
noncomputable def c2776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2776tl c2776tr
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2776t⟩
theorem c2776tl_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tl.values = true := by
  decide +kernel
theorem c2776tr_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tr.values = true := by
  decide +kernel
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2776tl c2776tr (by decide +kernel) c2776tl_closed c2776tr_closed
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 4638567487
noncomputable def c2777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cbc3103c80310000c3cf0f3031
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc33f3c8ccef33830f
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2777t⟩
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tl.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 8478567487
noncomputable def c2778tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c40031fc0c40c3c000000c000c0f03c3c
noncomputable def c2778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc4f3f1fcfc4fcf1ffcc4f0f1fc3c7fcf1
noncomputable def c2778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c2778tll c2778tlr
noncomputable def c2778tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c330f03c3c3f330ccccf3333fcccf0330ff38ffce0cf3800f23c338fcce3cf38fc33
noncomputable def c2778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2778tl c2778tr
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2778t⟩
theorem c2778tll_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tll.values = true := by
  decide +kernel
theorem c2778tlr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlr.values = true := by
  decide +kernel
theorem c2778tl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c2778tll c2778tlr (by decide +kernel) c2778tll_closed c2778tlr_closed
theorem c2778tr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tr.values = true := by
  decide +kernel
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2778tl c2778tr (by decide +kernel) c2778tl_closed c2778tr_closed
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 11038567487
noncomputable def c2779tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f331fc0c43c31ff0c4003100000303c0f0f03031
noncomputable def c2779tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffc7f3f10ffc7fcf10c3c7f0f10f3c433f1
noncomputable def c2779tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c2779tll c2779tlr
noncomputable def c2779trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff38f3ce03f38fcce0303800ce3c33803ce
noncomputable def c2779trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cff330cc3cf3333c0ccfc3300ccc0f33
noncomputable def c2779tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c2779trl c2779trr
noncomputable def c2779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2779tl c2779tr
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2779t⟩
theorem c2779tll_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tll.values = true := by
  decide +kernel
theorem c2779tlr_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tlr.values = true := by
  decide +kernel
theorem c2779tl_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c2779tll c2779tlr (by decide +kernel) c2779tll_closed c2779tlr_closed
theorem c2779trl_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779trl.values = true := by
  decide +kernel
theorem c2779trr_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779trr.values = true := by
  decide +kernel
theorem c2779tr_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c2779trl c2779trr (by decide +kernel) c2779trl_closed c2779trr_closed
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2779tl c2779tr (by decide +kernel) c2779tl_closed c2779tr_closed
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 17438567487
noncomputable def c2780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ccccef33833f33cbc3103cbc3c0000c3c00c7cf2
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2780t⟩
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  decide +kernel
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 21278567487
noncomputable def c2781t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f003c8f0ce3c0cc003100000303c033f3f031
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2781t⟩
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781t.values = true := by
  decide +kernel
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 23838567487
noncomputable def c2782tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc43cf10cfc7f03100000303c000c430f1
noncomputable def c2782tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc033303ccc0fce3c3380cce00f38f033
noncomputable def c2782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2782tl c2782tr
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2782t⟩
theorem c2782tl_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782tl.values = true := by
  decide +kernel
theorem c2782tr_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782tr.values = true := by
  decide +kernel
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2782tl c2782tr (by decide +kernel) c2782tl_closed c2782tr_closed
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 2100967487
noncomputable def c2783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4ffcfff0031f0f03fc000303c30f33fc
noncomputable def c2783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f0ccccff3c8cfe03cb0f233cbcfe
noncomputable def c2783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2783tl c2783tr
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2783t⟩
theorem c2783tl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tl.values = true := by
  decide +kernel
theorem c2783tr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tr.values = true := by
  decide +kernel
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2783tl c2783tr (by decide +kernel) c2783tl_closed c2783tr_closed
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 14900967487
noncomputable def c2784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3f80f233fbc3300c4ffcfff3c3c0000c3c0ff3c31
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2784t⟩
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  decide +kernel
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 18740967487
noncomputable def c2785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cccfef3fbc3ff0c7ffc00c43fc0000c3c3ff00f2
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2785t⟩
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  decide +kernel
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 21300967487
noncomputable def c2786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffcfe03c8cfef0cfffc00c43fc0000c3c3ff3c31
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2786t⟩
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  decide +kernel
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 824183487
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3400d03370cd00c70310000c3cf0f3c31
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3c8cfef3fb0f23f37fcd03c8cf2
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 824215487
noncomputable def c2788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf037f0df3c7c31fcc7ff1fcf033c3cf0c3c0000300f0f0031
noncomputable def c2788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cfc33fccfcf33ff8cfef3fbfcd0f34fcd03cbffe
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2788t⟩
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tl.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tr.values = true := by
  decide +kernel
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 824223487
noncomputable def c2789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc34f0d3037ff10037c0dfcc7c310cc4f3c0000c3c00c7cf1
noncomputable def c2789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc333ffbffefccc0f233f8fcdf3343cdff37cfe
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2789t⟩
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tl.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tr.values = true := by
  decide +kernel
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 824263487
noncomputable def c2790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3303c8ffdfff4cfef3f7c3d33f40310000c3cf0c43fd
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2790t⟩
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  decide +kernel
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 824271487
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0cfffd03c8cfef0c43fd0000c3c00c4ffd
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 2107367487
noncomputable def c2792tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcc3f0cfcf3f0c3c0003000c0f3c3c
noncomputable def c2792tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8c31fff0031c0c7c31
noncomputable def c2792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2792tll c2792tlr
noncomputable def c2792trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe33fbcfe0ff80fecfc8ff2ffcb0fe
noncomputable def c2792trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0ffff8c33f0cfc0f
noncomputable def c2792tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2792trl c2792trr
noncomputable def c2792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2792tl c2792tr
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2792t⟩
theorem c2792tll_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tll.values = true := by
  decide +kernel
theorem c2792tlr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tlr.values = true := by
  decide +kernel
theorem c2792tl_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2792tll c2792tlr (by decide +kernel) c2792tll_closed c2792tlr_closed
theorem c2792trl_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792trl.values = true := by
  decide +kernel
theorem c2792trr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792trr.values = true := by
  decide +kernel
theorem c2792tr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2792trl c2792trr (by decide +kernel) c2792trl_closed c2792trr_closed
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2792tl c2792tr (by decide +kernel) c2792tl_closed c2792tr_closed
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 5947367487
noncomputable def c2793tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313ff3ffc00c4cfc0000c3cf0f3cfc
noncomputable def c2793tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc8cf2f0c40f2c3cbcf2
noncomputable def c2793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2793tll c2793tlr
noncomputable def c2793trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333ffbffe00cc3fec3f8cfef3fb3fe
noncomputable def c2793trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cfcf3c0cf003f00ff03f0cf
noncomputable def c2793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2793trl c2793trr
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2793t⟩
theorem c2793tll_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tll.values = true := by
  decide +kernel
theorem c2793tlr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tlr.values = true := by
  decide +kernel
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2793tll c2793tlr (by decide +kernel) c2793tll_closed c2793tlr_closed
theorem c2793trl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793trl.values = true := by
  decide +kernel
theorem c2793trr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793trr.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2793trl c2793trr (by decide +kernel) c2793trl_closed c2793trr_closed
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 11067367487
noncomputable def c2794tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc31fccc43ffc000c7f0310c3f03cfc00000303c0f0f033fc
noncomputable def c2794tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf80ff20c0f83c3efffc400f2fc3c7fcf1fcfc403f2
noncomputable def c2794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c2794tll c2794tlr
noncomputable def c2794trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc0ffe0fff8fffe3f3f833fe003f8f0fe033f8f3fe
noncomputable def c2794trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cf0cf3f33cf3cf3f03cf30f3ccccff333c03cff0f
noncomputable def c2794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64563) c2794trl c2794trr
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16190) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2794t⟩
theorem c2794tll_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794tll.values = true := by
  decide +kernel
theorem c2794tlr_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794tlr.values = true := by
  decide +kernel
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c2794tll c2794tlr (by decide +kernel) c2794tll_closed c2794tlr_closed
theorem c2794trl_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794trl.values = true := by
  decide +kernel
theorem c2794trr_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794trr.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64563) c2794trl c2794trr (by decide +kernel) c2794trl_closed c2794trr_closed
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16190) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 12347367487
noncomputable def c2795tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c7fc31000c43031fc0c43cfc0cff03c3c00000303c0c3f03ffc
noncomputable def c2795tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fe3f3f803f203fc800fefcfc7fff1ffcc7f0f1ff3c400f2
noncomputable def c2795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c2795tll c2795tlr
noncomputable def c2795trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c03cfc333ccccff333fff800333cff80ffe0fff8f033
noncomputable def c2795trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3cff0f3c33cfccf0cc3cf30f0303c3c0f3f03c3f0f
noncomputable def c2795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c2795trl c2795trr
noncomputable def c2795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2795tl c2795tr
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2795t⟩
theorem c2795tll_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tll.values = true := by
  decide +kernel
theorem c2795tlr_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tlr.values = true := by
  decide +kernel
theorem c2795tl_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c2795tll c2795tlr (by decide +kernel) c2795tll_closed c2795tlr_closed
theorem c2795trl_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795trl.values = true := by
  decide +kernel
theorem c2795trr_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795trr.values = true := by
  decide +kernel
theorem c2795tr_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c2795trl c2795trr (by decide +kernel) c2795trl_closed c2795trr_closed
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2795tl c2795tr (by decide +kernel) c2795tl_closed c2795tr_closed
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 17467367487
noncomputable def c2796tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fefc3f800f203fcbf03e0fff0003100000303c0cff3f031
noncomputable def c2796tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fffcf0333c3fcf3ff0fff8fffe3cffbf3fe03ffbfffe
noncomputable def c2796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c2796tl c2796tr
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2796t⟩
theorem c2796tl_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tl.values = true := by
  decide +kernel
theorem c2796tr_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tr.values = true := by
  decide +kernel
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c2796tl c2796tr (by decide +kernel) c2796tl_closed c2796tr_closed
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 18747367487
noncomputable def c2797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbc3103c8ffc0000c3c33f0031
noncomputable def c2797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffffef3f83fe3ffbc33
noncomputable def c2797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2797tl c2797tr
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2797t⟩
theorem c2797tl_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tl.values = true := by
  decide +kernel
theorem c2797tr_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tr.values = true := by
  decide +kernel
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2797tl c2797tr (by decide +kernel) c2797tl_closed c2797tr_closed
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 21307367487
noncomputable def c2798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2fff0031f0c7cfc0000c3c33f0ffc
noncomputable def c2798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffe33fbcfe0ffbffe
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2798t⟩
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tl.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tr.values = true := by
  decide +kernel
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 23867367487
noncomputable def c2799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbc3103c8ffc0000c3c33f0031
noncomputable def c2799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffffef3f83fe3ffbc33
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2799t⟩
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tl.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tr.values = true := by
  decide +kernel
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 17470567487
noncomputable def c2800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcfef0cc3fff0c40f20000c3c00c4cfe
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2800t⟩
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  decide +kernel
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
