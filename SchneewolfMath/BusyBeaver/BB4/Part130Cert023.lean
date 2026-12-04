import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c2705M : Machine 4 := unpackMachine4 15232715437
noncomputable def c2705tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c2705tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ffcfff0cfcf0f0f3cfcf3cfc
noncomputable def c2705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c2705tll c2705tlr
noncomputable def c2705trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf083020308fcd3337ccd0f37fcd
noncomputable def c2705trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3f03fc33f03cc3f300fcf3f
noncomputable def c2705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2705trl c2705trr
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2705t⟩
theorem c2705tll_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tll.values = true := by
  decide +kernel
theorem c2705tlr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tlr.values = true := by
  decide +kernel
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c2705tll c2705tlr (by decide +kernel) c2705tll_closed c2705tlr_closed
theorem c2705trl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705trl.values = true := by
  decide +kernel
theorem c2705trr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705trr.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2705trl c2705trr (by decide +kernel) c2705trl_closed c2705trr_closed
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 15232771437
noncomputable def c2706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc3c203cfcfd0304cfd0c08ffcf3f03fcf0f0030f0c0c3c33f3ffc
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2706t⟩
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  decide +kernel
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 15232779437
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c1f0f0cfc00c3c3030f3cfc
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0f30fcc0fffff4302f3f43fd3ff43c2
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 15232795437
noncomputable def c2708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffc0f30c083c203fccfdf3f00c1f0f0030f0c0c3c33f3cfd
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2708t⟩
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  decide +kernel
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 15251843457
noncomputable def c2709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff0f0800e303bc010304c3c00c003c3004302
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2709t⟩
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  decide +kernel
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 15271043457
noncomputable def c2710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e03cc0c100c0c3cf004302
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2710t⟩
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  decide +kernel
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 15290243457
noncomputable def c2711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f80f3030430200c0c3cf0043c2
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2711t⟩
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  decide +kernel
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 15293443457
noncomputable def c2712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e03cc0c100c0c3cf004302
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2712t⟩
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  decide +kernel
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 15232651477
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33023c0bc02c334c020c080c1c30403c00c0c3030f00cd
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff03cf0f3c0fcfc2ff083c2330bcc2cf0b033
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 15232659477
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0b3023c0bc02000b0020c080cdc30400d000403030c0c3c03070cd
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ffc3cf03303cc03fff0b3c23f0bcc2c308cc20f08033
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 15232675477
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02f008302cc0b0c10334c3c00c0c3003070cd
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc3cc03fc0fffc2c0cf3c2f3083c23f080f3
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 15232691477
noncomputable def c2716tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x174680039f8ed1a000e7e31b5807ebe00637ebb97700007aeebe00031ebbbbb018e8e7ebd0c6d739faf4018d800058c0000000060178d8000180c6d639faf4018ece7ebd0
noncomputable def c2716tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc76801cfcd76ba0e73f3506363f5dcb418dcfd772ddae801cfcd7b46ce739f80000000c807b468e739f8ed1a01ce7e17468e739f85d1b39ce7e00005dd7201
noncomputable def c2716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1599473138168) c2716tll c2716tlr
noncomputable def c2716trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18e8fd7a3ac6d73f5e8e80003af1c1ac6d600270680000071c1ac6d63f5e8eb1b5800030200000190c0b6bc0003f6ddae939cfcd71da4e73f3500313f5ddd40003ae4302
noncomputable def c2716trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdae939f9b7f1da4e7e6dfc76801f9b7f6ba0e7e6dfc76839f9b7c00c0003dc70031775f71c0035dd7893dacc000120c0030003893daf0000369f6ba007e6df
noncomputable def c2716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107055249978) c2716trl c2716trr
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3425788444469) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cfc39f803f4fd71faf775e7398e7300e7ebb80018000), (unpackWindows 8 3 5 0x63a0c6f6bc0018c769b5d31b58000), c2716t⟩
theorem c2716tll_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tll.values = true := by
  decide +kernel
theorem c2716tlr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tlr.values = true := by
  decide +kernel
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1599473138168) c2716tll c2716tlr (by decide +kernel) c2716tll_closed c2716tlr_closed
theorem c2716trl_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trl.values = true := by
  decide +kernel
theorem c2716trr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trr.values = true := by
  decide +kernel
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107055249978) c2716trl c2716trr (by decide +kernel) c2716trl_closed c2716trr_closed
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3425788444469) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 15232707477
noncomputable def c2717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02f008302cc0b0c10334c3c00c0c3003070cd
noncomputable def c2717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3cf03f3f0bfc2f3083c2cf0b033
noncomputable def c2717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2717tl c2717tr
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2717t⟩
theorem c2717tl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tl.values = true := by
  decide +kernel
theorem c2717tr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tr.values = true := by
  decide +kernel
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2717tl c2717tr (by decide +kernel) c2717tl_closed c2717tr_closed
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 15232731477
noncomputable def c2718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02f008302cc0b0c103f4c3c00c0c3003070fd
noncomputable def c2718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3cf03f3f0bfc2f3083c2cf0b033
noncomputable def c2718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2718tl c2718tr
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2718t⟩
theorem c2718tl_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tl.values = true := by
  decide +kernel
theorem c2718tr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tr.values = true := by
  decide +kernel
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2718tl c2718tr (by decide +kernel) c2718tl_closed c2718tr_closed
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 15232755477
noncomputable def c2719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc08f02f008cfdf3f430203f40c1c307c3000c0c3030f30fd
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff30ff0f3c0ffc3fc0ccfc2ff083c2330bcc2cf080f3
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2719t⟩
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tl.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 15232787477
noncomputable def c2720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02f008302cc0b0c103f4c3c00c0c3003070fd
noncomputable def c2720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3cf03f3f0bfc2f3083c2cf0b033
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2720t⟩
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tl.values = true := by
  decide +kernel
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tr.values = true := by
  decide +kernel
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 15235843497
noncomputable def c2721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08302cc08f0230f00c100c003cc0f30c1
noncomputable def c2721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc0f3c3cc0ff3338c333f080cec33bc33
noncomputable def c2721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2721tl c2721tr
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2721t⟩
theorem c2721tl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tl.values = true := by
  decide +kernel
theorem c2721tr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tr.values = true := by
  decide +kernel
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2721tl c2721tr (by decide +kernel) c2721tl_closed c2721tr_closed
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 15251843497
noncomputable def c2722tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33803ce03304030200f080f3c0fcf0303c000c00f3000cf000c1
noncomputable def c2722tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff3cfcc3ff33ffcc0cf30f3cc00f30ff38f0330c3cc33f3
noncomputable def c2722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c2722tl c2722tr
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2722t⟩
theorem c2722tl_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722tl.values = true := by
  decide +kernel
theorem c2722tr_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722tr.values = true := by
  decide +kernel
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c2722tl c2722tr (by decide +kernel) c2722tl_closed c2722tr_closed
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 15267843497
noncomputable def c2723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fccfef3fbc33030430200c0c3cf0f03c2
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2723t⟩
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  decide +kernel
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 15283843497
noncomputable def c2724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffc3333fbcfe03cc302fff00c10ff003030f3c3c3ff03c2
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2724t⟩
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  decide +kernel
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 15232643537
noncomputable def c2725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0f083c10c080f33ff0cfc0ff0c3c00c03f003f00c1
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2725t⟩
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  decide +kernel
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 15251843577
noncomputable def c2726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c203380f33cf00c100c033030f0302
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2726t⟩
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  decide +kernel
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 15258243577
noncomputable def c2727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ce03cc30200c0c3c03043c2
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2727t⟩
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  decide +kernel
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 15267843577
noncomputable def c2728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe03cc30200c0c3c03043c2
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2728t⟩
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  decide +kernel
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 15283843577
noncomputable def c2729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0ff83c203f80f30f04ffc0304c3c00c03f033f0302
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2729t⟩
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  decide +kernel
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 15287043577
noncomputable def c2730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc0fe0ff83f30c080c10f04cfc00c0c3c3ff03c2
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2730t⟩
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  decide +kernel
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 15290243577
noncomputable def c2731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe03cc30200c0c3c03043c2
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2731t⟩
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  decide +kernel
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 15293443577
noncomputable def c2732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f303f83fe0fcc0c10c08cfc00c0c3c3ff03c2
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2732t⟩
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  decide +kernel
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 15232643597
noncomputable def c2733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f080f3030403030f0302
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2733t⟩
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  decide +kernel
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 16519051217
noncomputable def c2734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c20c380f33304c0d00c30300304302
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2734t⟩
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  decide +kernel
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 16522251217
noncomputable def c2735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc0f300fc30e0f0800e00cc30230340020304030c0c0c0133040c2
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2735t⟩
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  decide +kernel
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 16525451217
noncomputable def c2736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c20c380f33304c0d00c30300304302
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2736t⟩
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  decide +kernel
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 16531851217
noncomputable def c2737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c10f304cff0333c0c3f000304c33033cc00c30000c0c030330c0c0f0
noncomputable def c2737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc00f300c380f0e033cc3f0d00c083c0d0ff04300d0cc3403c2
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2737t⟩
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737tl.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737tr.values = true := by
  decide +kernel
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 16535051217
noncomputable def c2738tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x4ccf030fc0cff030cc0cf30000c0c030330c0c0f0
noncomputable def c2738tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc10c3043cc10cf043f01030043c010cc0400c1
noncomputable def c2738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c2738tll c2738tlr
noncomputable def c2738trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0e0030803c20003800020f034330d0fc340302
noncomputable def c2738trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff000fc0c3f003fc00f303c380033030cc0cf3
noncomputable def c2738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c2738trl c2738trr
noncomputable def c2738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2738tl c2738tr
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2738t⟩
theorem c2738tll_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738tll.values = true := by
  decide +kernel
theorem c2738tlr_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738tlr.values = true := by
  decide +kernel
theorem c2738tl_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c2738tll c2738tlr (by decide +kernel) c2738tll_closed c2738tlr_closed
theorem c2738trl_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738trl.values = true := by
  decide +kernel
theorem c2738trr_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738trr.values = true := by
  decide +kernel
theorem c2738tr_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c2738trl c2738trr (by decide +kernel) c2738trl_closed c2738trr_closed
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2738tl c2738tr (by decide +kernel) c2738tl_closed c2738tr_closed
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 16538251217
noncomputable def c2739t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc00ff00ccc03c200c3800f300c08300d0300800c1000c0c0300c3040cc2
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2739t⟩
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739t.values = true := by
  decide +kernel
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 16541451217
noncomputable def c2740tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0303c0ccf030fc0c330000c0c030330c0cf30
noncomputable def c2740tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff043cc10cf0400c10f00433010fc0430c1
noncomputable def c2740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c2740tll c2740tlr
noncomputable def c2740trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30e00f08000e0303803020f034330d0fc3400c2
noncomputable def c2740trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc0c3f003fc0cf3000cc0c33003cc003f
noncomputable def c2740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c2740trl c2740trr
noncomputable def c2740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2740tl c2740tr
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2740t⟩
theorem c2740tll_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tll.values = true := by
  decide +kernel
theorem c2740tlr_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tlr.values = true := by
  decide +kernel
theorem c2740tl_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c2740tll c2740tlr (by decide +kernel) c2740tll_closed c2740tlr_closed
theorem c2740trl_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740trl.values = true := by
  decide +kernel
theorem c2740trr_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740trr.values = true := by
  decide +kernel
theorem c2740tr_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c2740trl c2740trr (by decide +kernel) c2740trl_closed c2740trr_closed
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2740tl c2740tr (by decide +kernel) c2740tl_closed c2740tr_closed
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 16551051217
noncomputable def c2741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c20cf80f33304c0d00c30300304302
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2741t⟩
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  decide +kernel
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 16554251217
noncomputable def c2742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc23008302cc0b0c13304c0100c30300304c0d
noncomputable def c2742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff03cf0f3c0fc33eccf803ecf08fc2c0fb033
noncomputable def c2742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2742tl c2742tr
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2742t⟩
theorem c2742tl_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tl.values = true := by
  decide +kernel
theorem c2742tr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tr.values = true := by
  decide +kernel
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2742tl c2742tr (by decide +kernel) c2742tl_closed c2742tr_closed
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 16557451217
noncomputable def c2743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbc0d0c083c23307cc100c30300304c0d
noncomputable def c2743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf303fccfffff80f3fcf83fe3ff8cf3
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2743t⟩
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tl.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tr.values = true := by
  decide +kernel
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 16567051217
noncomputable def c2744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c10ff0400c10c3040cc1333c0c3f0000c0c030303c0cff0
noncomputable def c2744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc00f3033cc00ff00f08033e0cc343f0d00c080f3e
noncomputable def c2744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2744tl c2744tr
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2744t⟩
theorem c2744tl_closed : every (GhostNGram.checkLocal c2744M c2744S 2) c2744tl.values = true := by
  decide +kernel
theorem c2744tr_closed : every (GhostNGram.checkLocal c2744M c2744S 2) c2744tr.values = true := by
  decide +kernel
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 2) c2744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2744tl c2744tr (by decide +kernel) c2744tl_closed c2744tr_closed
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 16570251217
noncomputable def c2745t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc00ff00f08033e003cc300d00c0800c1000c0c0300c3040cc2
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c2745t⟩
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 2) c2745t.values = true := by
  decide +kernel
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 16573451217
noncomputable def c2746tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0400c10c30433c1333c0c3f0000c0c030303c0cff0
noncomputable def c2746tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc00f3033cc00ff00f08033e0cc343f0d00c080f3e
noncomputable def c2746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c2746tl c2746tr
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2746t⟩
theorem c2746tl_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746tl.values = true := by
  decide +kernel
theorem c2746tr_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746tr.values = true := by
  decide +kernel
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 2) c2746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c2746tl c2746tr (by decide +kernel) c2746tl_closed c2746tr_closed
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 16531859217
noncomputable def c2747tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304301cc04f01000700100c303030c0c01
noncomputable def c2747tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x302cc08002c008c023c340cd0034c0d0c370cd
noncomputable def c2747tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2747tll c2747tlr
noncomputable def c2747trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330e00cc00ec03830e0f0b3c2030b0c23308fc2
noncomputable def c2747trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc33fccfc0ffc3cc03f0ccf33303cf03f
noncomputable def c2747tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2747trl c2747trr
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2747t⟩
theorem c2747tll_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tll.values = true := by
  decide +kernel
theorem c2747tlr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tlr.values = true := by
  decide +kernel
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2747tll c2747tlr (by decide +kernel) c2747tll_closed c2747tlr_closed
theorem c2747trl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747trl.values = true := by
  decide +kernel
theorem c2747trr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747trr.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2747trl c2747trr (by decide +kernel) c2747trl_closed c2747trr_closed
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 16563859217
noncomputable def c2748tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c133043c103073013c070c13004001c0070f000c00f033c0301
noncomputable def c2748tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xb002cf34ccd0f34fcd033730d3c34c0d003700d0c370cd
noncomputable def c2748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2748tll c2748tlr
noncomputable def c2748trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf8033c0f8fc200f833e0f0b0c23308f020c0b302030b3c2
noncomputable def c2748trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fc33fccff0ff00fc3f3cfcc0f30ccf333c3cf03f
noncomputable def c2748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2748trl c2748trr
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2748t⟩
theorem c2748tll_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tll.values = true := by
  decide +kernel
theorem c2748tlr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tlr.values = true := by
  decide +kernel
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2748tll c2748tlr (by decide +kernel) c2748tll_closed c2748tlr_closed
theorem c2748trl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748trl.values = true := by
  decide +kernel
theorem c2748trr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748trr.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2748trl c2748trr (by decide +kernel) c2748trl_closed c2748trr_closed
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 16515867217
noncomputable def c2749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c308302cc08f02c304c0d00c0c010307002
noncomputable def c2749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff0f300fc0ffc038033cf08fc200380f3
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2749t⟩
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  decide +kernel
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 16531867217
noncomputable def c2750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c08302cc0b0cd3c340cdc008cc103070c13004030c0c0c303c04c0d
noncomputable def c2750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc33f03ff0f30ccc0f300ff30ec03830e3f0b0c20f0b3c20038033
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2750t⟩
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tl.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tr.values = true := by
  decide +kernel
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 16547867217
noncomputable def c2751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc08f02c3370020c0b0c13034c0100c0c3003040cd
noncomputable def c2751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff03cf0f300fc03ec0fb3c2c3083c23f08033
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2751t⟩
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tl.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tr.values = true := by
  decide +kernel
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 16563867217
noncomputable def c2752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc304cc13004f0103043f0cfc30f000c00f033c0ff0
noncomputable def c2752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc08f023f370020c08ccd0f34c0dcf04fc13c373cd
noncomputable def c2752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2752tll c2752tlr
noncomputable def c2752trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffb3feccf80fec3f803ec0fb3c2c3083c23f0833e
noncomputable def c2752trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc33f03ff0ff0fcf3f30ccc0f3c3cc03f
noncomputable def c2752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2752trl c2752trr
noncomputable def c2752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2752tl c2752tr
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2752t⟩
theorem c2752tll_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tll.values = true := by
  decide +kernel
theorem c2752tlr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tlr.values = true := by
  decide +kernel
theorem c2752tl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2752tll c2752tlr (by decide +kernel) c2752tll_closed c2752tlr_closed
theorem c2752trl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752trl.values = true := by
  decide +kernel
theorem c2752trr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752trr.values = true := by
  decide +kernel
theorem c2752tr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2752trl c2752trr (by decide +kernel) c2752trl_closed c2752trr_closed
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2752tl c2752tr (by decide +kernel) c2752tl_closed c2752tr_closed
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 16531875217
noncomputable def c2753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330b3023c0b0cd3c340cd0c08cc103070c13004030c0c0c303c04c0d
noncomputable def c2753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff33f03ff03fc3cc03f0cff333cc3b033c03b3c23f0800e0c380f3
noncomputable def c2753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2753tl c2753tr
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2753t⟩
theorem c2753tl_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tl.values = true := by
  decide +kernel
theorem c2753tr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tr.values = true := by
  decide +kernel
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2753tl c2753tr (by decide +kernel) c2753tl_closed c2753tr_closed
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 16563875217
noncomputable def c2754tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c1c304cc133c0c0100c00f0c3c0f01
noncomputable def c2754tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302cf34fcd0c08ccd3f04c0d3c343cd
noncomputable def c2754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2754tll c2754tlr
noncomputable def c2754trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc33eccfb0333f0803e33083c2cf0b03e
noncomputable def c2754trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff03fc3cc3f3cfcf33f
noncomputable def c2754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2754trl c2754trr
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2754t⟩
theorem c2754tll_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tll.values = true := by
  decide +kernel
theorem c2754tlr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tlr.values = true := by
  decide +kernel
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2754tll c2754tlr (by decide +kernel) c2754tll_closed c2754tlr_closed
theorem c2754trl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754trl.values = true := by
  decide +kernel
theorem c2754trr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754trr.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2754trl c2754trr (by decide +kernel) c2754trl_closed c2754trr_closed
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 16512691237
noncomputable def c2755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc0d00c000c0304302
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2755t⟩
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  decide +kernel
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 16512691337
noncomputable def c2756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc0d00c000c0304302
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2756t⟩
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  decide +kernel
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 16512691437
noncomputable def c2757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fc3023c340cd0f0803c030433000c0c303cc0c0d
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2757t⟩
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  decide +kernel
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 16512691537
noncomputable def c2758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fc3c23f3430203ccf0d0f04c0d0cf003003c003c0304ccd
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2758t⟩
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  decide +kernel
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 16512691557
noncomputable def c2759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc0d00c003c0304302
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2759t⟩
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  decide +kernel
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 16512691597
noncomputable def c2760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc0d00c003c0304302
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2760t⟩
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  decide +kernel
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 16512731337
noncomputable def c2761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0ff33f43020f0bc0c030400c00c3c303030c3d
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2761t⟩
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  decide +kernel
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 16512731357
noncomputable def c2762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3020f080f30304c3d00c3c30f030cfd
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2762t⟩
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  decide +kernel
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 16512731437
noncomputable def c2763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303ffcfd0c083c20304c3d00c3c30f0f0cfd
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2763t⟩
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  decide +kernel
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 16512731537
noncomputable def c2764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fc30230f4cfd3ff43c2
noncomputable def c2764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2764tl c2764tr
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2764t⟩
theorem c2764tl_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tl.values = true := by
  decide +kernel
theorem c2764tr_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tr.values = true := by
  decide +kernel
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2764tl c2764tr (by decide +kernel) c2764tl_closed c2764tr_closed
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 16512731557
noncomputable def c2765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3020f080f30304c3d00c3c30f0f0cfd
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2765t⟩
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  decide +kernel
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 16512731597
noncomputable def c2766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03cc3020f080ff33f4c3df0f7c3c00c3c300307cfd
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2766t⟩
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  decide +kernel
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 16515947217
noncomputable def c2767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330bcc2cc08f02fc08c3df0080c100c0c01c304302
noncomputable def c2767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fc0f3c3cf03f003b00ecf08fc2ff0b033
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2767t⟩
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tl.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tr.values = true := by
  decide +kernel
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 16547947217
noncomputable def c2768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0b3023c0bc0233f7cfd0c080fdc304c3d300403030c3c3003070fd
noncomputable def c2768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffc0fc0ff03cfc3ec0cf0f3c0fbfc200fb3c2f3083c23f08c3e
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2768t⟩
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  decide +kernel
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 16512771237
noncomputable def c2769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0c083c203cc0c100c000c0330c3d
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2769t⟩
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  decide +kernel
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 16512771257
noncomputable def c2770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03043c100f40cc00c00f00fc03cc
noncomputable def c2770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fc30233f43fd3ff43c2
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2770t⟩
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tl.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tr.values = true := by
  decide +kernel
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 16512771337
noncomputable def c2771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3020f080f30304c3d00c03300330f3d
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2771t⟩
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  decide +kernel
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 16512771377
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc3d00c00cc0304302
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 16512771437
noncomputable def c2773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c2773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203cfcfd0304c3d33f4302
noncomputable def c2773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2773tl c2773tr
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2773t⟩
theorem c2773tl_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tl.values = true := by
  decide +kernel
theorem c2773tr_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tr.values = true := by
  decide +kernel
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2773tl c2773tr (by decide +kernel) c2773tl_closed c2773tr_closed
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 16512771457
noncomputable def c2774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc3d00c00fc0304302
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2774t⟩
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  decide +kernel
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 16512771537
noncomputable def c2775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0f08ffd0c080f330f40c10f040fc00c03f00ff0cfd
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2775t⟩
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  decide +kernel
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 16512771557
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc3020f083f333f43c130f43fc00c00fc0304ffd
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 16512771577
noncomputable def c2777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c203ccc3d00c00fc0304302
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2777t⟩
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  decide +kernel
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 16512771597
noncomputable def c2778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f30c083c20fccc3d33f43fc00c00fc0304ffd
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2778t⟩
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  decide +kernel
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 16512779217
noncomputable def c2779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cc3020f083f30ff40fd33f43c100c00c130f4ffd
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2779t⟩
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  decide +kernel
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 16512795217
noncomputable def c2780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f080f330f40300304302
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2780t⟩
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  decide +kernel
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 17795843257
noncomputable def c2781tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c130f0730c1c030430c100f04c00cc000400f0000c0c030c03c000c1
noncomputable def c2781tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c2cc30b3f0233c083f0230308c30203c0803020c00b3002c0c0b0f02
noncomputable def c2781tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c2781tll c2781tlr
noncomputable def c2781trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cecc33b030e0c038030e30c38cfc20ff080fc2c0f08c3c2c3f0b3fc2
noncomputable def c2781trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303ff30fff00ff300fc00ff00fff03f330fcf00f3300cc00f300fcf003f
noncomputable def c2781tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c2781trl c2781trr
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2781t⟩
theorem c2781tll_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tll.values = true := by
  decide +kernel
theorem c2781tlr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tlr.values = true := by
  decide +kernel
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c2781tll c2781tlr (by decide +kernel) c2781tll_closed c2781tlr_closed
theorem c2781trl_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781trl.values = true := by
  decide +kernel
theorem c2781trr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781trr.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c2781trl c2781trr (by decide +kernel) c2781trl_closed c2781trr_closed
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 17795843457
noncomputable def c2782tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc307300100304c0c1003c300f0000c30030300c0c03c
noncomputable def c2782tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c203c083f02cfc08330200f04c3c100c0b3302
noncomputable def c2782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c2782tll c2782tlr
noncomputable def c2782trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30e0c03b300e00c3b3fc2ccf080fc20ff08c00e
noncomputable def c2782trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3ff003fcc0ff00ffc03f3cc33800f3303ccc3f3
noncomputable def c2782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2782trl c2782trr
noncomputable def c2782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c2782tl c2782tr
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2782t⟩
theorem c2782tll_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782tll.values = true := by
  decide +kernel
theorem c2782tlr_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782tlr.values = true := by
  decide +kernel
theorem c2782tl_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c2782tll c2782tlr (by decide +kernel) c2782tll_closed c2782tlr_closed
theorem c2782trl_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782trl.values = true := by
  decide +kernel
theorem c2782trr_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782trr.values = true := by
  decide +kernel
theorem c2782tr_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2782trl c2782trr (by decide +kernel) c2782trl_closed c2782trr_closed
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c2782tl c2782tr (by decide +kernel) c2782tl_closed c2782tr_closed
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 17799043217
noncomputable def c2783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc20c0b3023c0b0c100c30010304c02
noncomputable def c2783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3cf03f03ff033cf08fc230380f3
noncomputable def c2783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2783tl c2783tr
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2783t⟩
theorem c2783tl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tl.values = true := by
  decide +kernel
theorem c2783tr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tr.values = true := by
  decide +kernel
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2783tl c2783tr (by decide +kernel) c2783tl_closed c2783tr_closed
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 17811843237
noncomputable def c2784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e03cc30200c000c03043c2
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2784t⟩
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  decide +kernel
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 17811843337
noncomputable def c2785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e03cc30200c000c03043c2
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2785t⟩
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  decide +kernel
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 17811843357
noncomputable def c2786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc20c00b300200c0800c1000c0000c000040002
noncomputable def c2786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff003cc003f300fc0033cc30803c20c038c033
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2786t⟩
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tl.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tr.values = true := by
  decide +kernel
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 17811843377
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2c30b30230083023c0b0c1000b00c00c000c0307002
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc3cc03fc0fc033c0ccfc20f0b3c230380f3
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 17811843397
noncomputable def c2788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3080302003083002000c0000c003073002
noncomputable def c2788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003f300fcc03300f08300e000cc00f3
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c2788t⟩
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tl.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tr.values = true := by
  decide +kernel
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 17811843457
noncomputable def c2789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc00e30380f3030430200c003c30043c2
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2789t⟩
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  decide +kernel
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 17811843497
noncomputable def c2790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fcc333c380ce3ccc3020f0803c00c03300304c0e
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2790t⟩
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  decide +kernel
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 17811843537
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fcfce3c38cce03cc3c20f043020cf003003c003c0304c0e
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 17811843557
noncomputable def c2792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e03cc30200c003c03043c2
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2792t⟩
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  decide +kernel
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 17811843577
noncomputable def c2793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c308302cc08f0203070c100c003cc0f0c02
noncomputable def c2793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ff0f300ff03f303b0330f0b3c23f080f3
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2793t⟩
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tl.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tr.values = true := by
  decide +kernel
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 17811843597
noncomputable def c2794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e03cc30200c003c03043c2
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2794t⟩
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  decide +kernel
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 17815091217
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e03cc30200c00c100343c2
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 17815171217
noncomputable def c2796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3f303fcfce3c38cce03cc3c20cf43020f0403003c00c100f4c0e
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2796t⟩
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  decide +kernel
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 17827859217
noncomputable def c2797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c080c20c0b002300b30233370c1c03400100c3c300304002
noncomputable def c2797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f03cf0f3c0fcc3e00cf3c233083c23f0b033
noncomputable def c2797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2797tl c2797tr
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2797t⟩
theorem c2797tl_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tl.values = true := by
  decide +kernel
theorem c2797tr_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797tr.values = true := by
  decide +kernel
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2797tl c2797tr (by decide +kernel) c2797tl_closed c2797tr_closed
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 17827867217
noncomputable def c2798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0b0cd333430203070c100c0c30f0c00cd
noncomputable def c2798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc0f3c3cc0ff00fb03e0f0b3c23f08c3e
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2798t⟩
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tl.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tr.values = true := by
  decide +kernel
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 17827875217
noncomputable def c2799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308302cc08f02c304ccd00c3c300304c02
noncomputable def c2799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3cf03f03ff033cf08fc230f80f3
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2799t⟩
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tl.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tr.values = true := by
  decide +kernel
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 17827899217
noncomputable def c2800tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5c3e3c71b4370f8f1c6d05dbfc6e1b4370ff1b86d005bfc6e1b4376ff1b86d0ddbf86e1b4016fe1b86d05dbf86e1b4170fe1b86d000000000602db48000180dc3f86e1b4170ff1b86d0
noncomputable def c2800tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1705f1b8a41dc17c6e290576de1b8a41dc1786e290416de1b8a41ddb786e290576d8003c25ddb6000f09400000032015dbe3c71b4376f8f1c6d005b6000f095705e1b8a41
noncomputable def c2800tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98665875152) c2800tlll c2800tllr
noncomputable def c2800tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16df1b8a595db7c6e2965705f1b8a59ddb786e296400071b8a59dc17c6e2967705e1b8a5905b786e296400061b8a595db7c6e290776df1b8a415c1786e296576de1b8a59
noncomputable def c2800tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb370dc7d82ecdc371f60b8370dc7d82ec01e39b6dbb0078e6db6e0dc371f576d8f1ca59ddb63c729677058f1ca5900003c729657058f1ca5905b63c7296400b0078e6d
noncomputable def c2800tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3809084148313) c2800tlrl c2800tlrr
noncomputable def c2800tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98232404545) c2800tll c2800tlr
noncomputable def c2800trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdc3ec68000638fb1addb6000123816d800048e5db60001238000006fb1a0000dc50c0adbb638dc7d00000190c0800b638dc7d82e18e371f6db8638dc7d82ed8e371f40006394302
noncomputable def c2800trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1705e38d862dc178e3618b705b70d862ddb601ced09705b70d86205b6dc3618b7058073b4205b601ced0adb86394faeb6e0dc53eba0b86394fae5c1601ced0976d8073b42
noncomputable def c2800trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248473137070) c2800trll c2800trlr
noncomputable def c2800trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2db861b85b782e1c6e16dc0030003793dc1601e21c816d807887282e186e16de0bb6394feeb6ed8e53fbadbb3714fee002cdc53fba0bb3714fee002d8e53fb97058078872
noncomputable def c2800trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20b800039e3b6e0000e78c00371b87d3b6ec000f73c00361b87d3000c3c71f4c00b71b8dbf002c3c736fc00b0003dbf82e03c716dedb80f1c5b7002d86e36fe0bb0003dcf
noncomputable def c2800trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3141887821239) c2800trrl c2800trrr
noncomputable def c2800tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98217547874) c2800trl c2800trr
noncomputable def c2800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3142631611517) c2800tl c2800tr
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1e39c6e30dc0078c71adc340018000), (unpackWindows 11 3 5 0x1bb6d76d82dbb6ed05d800b5b7082e1b82d7058000), c2800t⟩
theorem c2800tlll_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tlll.values = true := by
  decide +kernel
theorem c2800tllr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tllr.values = true := by
  decide +kernel
theorem c2800tll_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98665875152) c2800tlll c2800tllr (by decide +kernel) c2800tlll_closed c2800tllr_closed
theorem c2800tlrl_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tlrl.values = true := by
  decide +kernel
theorem c2800tlrr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tlrr.values = true := by
  decide +kernel
theorem c2800tlr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3809084148313) c2800tlrl c2800tlrr (by decide +kernel) c2800tlrl_closed c2800tlrr_closed
theorem c2800tl_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98232404545) c2800tll c2800tlr (by decide +kernel) c2800tll_closed c2800tlr_closed
theorem c2800trll_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800trll.values = true := by
  decide +kernel
theorem c2800trlr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800trlr.values = true := by
  decide +kernel
theorem c2800trl_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248473137070) c2800trll c2800trlr (by decide +kernel) c2800trll_closed c2800trlr_closed
theorem c2800trrl_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800trrl.values = true := by
  decide +kernel
theorem c2800trrr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800trrr.values = true := by
  decide +kernel
theorem c2800trr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3141887821239) c2800trrl c2800trrr (by decide +kernel) c2800trrl_closed c2800trrr_closed
theorem c2800tr_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98217547874) c2800trl c2800trr (by decide +kernel) c2800trl_closed c2800trr_closed
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 2) c2800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3142631611517) c2800tl c2800tr (by decide +kernel) c2800tl_closed c2800tr_closed
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 17827915217
noncomputable def c2801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc20f08302cc08f02c304ccd00c3c300304c02
noncomputable def c2801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc33fccfc0ff03cf0f33f08c3ec0cf03f
noncomputable def c2801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2801tl c2801tr
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2801t⟩
theorem c2801tl_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tl.values = true := by
  decide +kernel
theorem c2801tr_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tr.values = true := by
  decide +kernel
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2801tl c2801tr (by decide +kernel) c2801tl_closed c2801tr_closed
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 17827939217
noncomputable def c2802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fcc3e0c083c2f0fbc3d33f7c0100c3c300307cfd
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2802t⟩
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  decide +kernel
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 17827947217
noncomputable def c2803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc3c230fbc3e33f7cfd00c3c300304302
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2803t⟩
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  decide +kernel
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 17827955217
noncomputable def c2804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f02330b302f0083023c08cfdf3f40c100c3c30c304c02
noncomputable def c2804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc3cf03ff0fcc3ec0ccfc20f0b3c2ff080f3
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2804t⟩
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tl.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tr.values = true := by
  decide +kernel
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 17831043217
noncomputable def c2805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc30200c3c0103043c2
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2805t⟩
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  decide +kernel
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 17843843237
noncomputable def c2806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f08c3e03cc0c100c000c0330302
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2806t⟩
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  decide +kernel
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 17843843277
noncomputable def c2807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203043c10c080cc00c00f00fc03cc
noncomputable def c2807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fc3fe30f80fe33f8ffe
noncomputable def c2807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2807tl c2807tr
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2807t⟩
theorem c2807tl_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tl.values = true := by
  decide +kernel
theorem c2807tr_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807tr.values = true := by
  decide +kernel
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2807tl c2807tr (by decide +kernel) c2807tl_closed c2807tr_closed
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 17843843337
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e3cf80f3030430200c033003303c2
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 17843843357
noncomputable def c2809tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c20300803020c30800c1000c000cc00c073002
noncomputable def c2809tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc03f00cfc033300f08303e300cc00f3
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2809t⟩
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tl.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809tr.values = true := by
  decide +kernel
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 2) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 17843843377
noncomputable def c2810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc30200c00cc03043c2
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2810t⟩
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  decide +kernel
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 17843843397
noncomputable def c2811t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fcc03f00cfc03330c0f8c033003cc0cc20c30b30c2cc00800300033000c100c0803c2
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2811t⟩
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811t.values = true := by
  decide +kernel
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 17843843537
noncomputable def c2812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff3ff8c3e33f80f30c080c10f040fc00c03f00ff03c2
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2812t⟩
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  decide +kernel
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 17843843557
noncomputable def c2813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff03cccfe3ff83f30f083c10c083fc00c00fc0304c3e
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2813t⟩
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  decide +kernel
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 17843843577
noncomputable def c2814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e03cc30200c00fc03043c2
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2814t⟩
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  decide +kernel
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 17843843597
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc0f333f8ffe0fcc3020f083fc00c00fc0304c3e
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 17847091217
noncomputable def c2816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e3cf80f3033430200c033003043c2
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2816t⟩
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  decide +kernel
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 17847171217
noncomputable def c2817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff3ff8c3e33f80f30c080fd0ff40c100c03f00f043c2
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2817t⟩
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  decide +kernel
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 19075843257
noncomputable def c2818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3083c23c08302cc080c200080c1c30700c00c000c0007002
noncomputable def c2818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fc03f03cf0f330fc03330cf0ce3f080ce333bc33
noncomputable def c2818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2818tl c2818tr
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2818t⟩
theorem c2818tl_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818tl.values = true := by
  decide +kernel
theorem c2818tr_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818tr.values = true := by
  decide +kernel
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2818tl c2818tr (by decide +kernel) c2818tl_closed c2818tr_closed
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 19075843457
noncomputable def c2819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b3023c083c203070c100c303c3004302
noncomputable def c2819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc3ccc3f03ffc33003b00e33380f3
noncomputable def c2819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2819tl c2819tr
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2819t⟩
theorem c2819tl_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tl.values = true := by
  decide +kernel
theorem c2819tr_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tr.values = true := by
  decide +kernel
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2819tl c2819tr (by decide +kernel) c2819tl_closed c2819tr_closed
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 19079051217
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0b3023c0b00d00c00c1c304302
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fc0f33f08ccef0cf0f3
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 19079091217
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b30d03370cd3cc00c100c0c300cc300d
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3ccc3f3cfff333338fcef0cc0f3
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 19091843237
noncomputable def c2822tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf0303f0cfc000cccc00f000c30300cc30f0
noncomputable def c2822tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08fc1ff043023307cc13c33f0c03043c1
noncomputable def c2822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2822tll c2822tlr
noncomputable def c2822trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf30fcfc33fccc0f3f338fce3c3bf0e333bfce
noncomputable def c2822trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff30ffc3f3cfccff
noncomputable def c2822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2822trl c2822trr
noncomputable def c2822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2822tl c2822tr
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2822t⟩
theorem c2822tll_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tll.values = true := by
  decide +kernel
theorem c2822tlr_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tlr.values = true := by
  decide +kernel
theorem c2822tl_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2822tll c2822tlr (by decide +kernel) c2822tll_closed c2822tlr_closed
theorem c2822trl_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822trl.values = true := by
  decide +kernel
theorem c2822trr_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822trr.values = true := by
  decide +kernel
theorem c2822tr_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2822trl c2822trr (by decide +kernel) c2822trl_closed c2822trr_closed
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2822tl c2822tr (by decide +kernel) c2822tl_closed c2822tr_closed
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 19091843257
noncomputable def c2823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3303ccc3f0c083c200c030c0304cce
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2823t⟩
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  decide +kernel
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 19091843277
noncomputable def c2824tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x25a927916690000000c804009279166996a49bf35929aa013cd6400249bf35929a926fcd64a6a404f3590009013cd6496a404f359352d013c8d00000000060012d013c8d0d53404f23425aa013cd64
noncomputable def c2824tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x352d722f94a0001c8be52812d722f94ad4b5c8b2528000722c94a04b5c8b252b54d722c94a04b204df8b812c8009e2ed4b200278b8000006430296a89e459a69aa2791669000001be46b52c8137e2e
noncomputable def c2824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2862905628265) c2824tll c2824tlr
noncomputable def c2824trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x12c800058fd532000120e99c8000483d4b404de9cb54d0009a7204b404de9ca595800048304b400269ca9aa0009e66d532002799b54d722c95204b5c8b254b52d722c95296a8002799b52d0009a72
noncomputable def c2824trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x96a8002737e5958009bf304b204f171e5a92791cbfa6a49e472ff52c813c5c70024000f2fe5a927917b3a6a49e45ecf54c8000ca796a8000329e9aa0000ca700249e45ecc0092791cbf
noncomputable def c2824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320595) c2824trl c2824trr
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3662921529674) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9e01374f2200240018000), (unpackWindows 12 3 5 0xd535a96812d6a99d4b209669aa4b54a6a52d480090000), c2824t⟩
theorem c2824tll_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tll.values = true := by
  decide +kernel
theorem c2824tlr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tlr.values = true := by
  decide +kernel
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2862905628265) c2824tll c2824tlr (by decide +kernel) c2824tll_closed c2824tlr_closed
theorem c2824trl_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824trl.values = true := by
  decide +kernel
theorem c2824trr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824trr.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320595) c2824trl c2824trr (by decide +kernel) c2824trl_closed c2824trr_closed
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3662921529674) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 19091843297
noncomputable def c2825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc3303ccc3f0c083c200c030c0304cce
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2825t⟩
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  decide +kernel
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 19091843337
noncomputable def c2826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f3bfce33383020f0bccefc3030c3c30c0c00c000cf0300c1
noncomputable def c2826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfcc3ff0fc3f303cfcf3ffcff3f
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2826t⟩
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tl.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tr.values = true := by
  decide +kernel
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 19091843357
noncomputable def c2827tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3080cc100008030203c300c01000c0033000c3000c1
noncomputable def c2827tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0330ff3800330c0cc3cce0033830ce0333833ce
noncomputable def c2827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c2827tll c2827tlr
noncomputable def c2827trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cc00f33c3cc0cf33cccc3f330f0ccfc330ccccff33
noncomputable def c2827trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0ccfc3f3f003fc0c3f3ffcc003f0c0fc3c3f
noncomputable def c2827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c2827trl c2827trr
noncomputable def c2827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c2827tl c2827tr
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2827t⟩
theorem c2827tll_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tll.values = true := by
  decide +kernel
theorem c2827tlr_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tlr.values = true := by
  decide +kernel
theorem c2827tl_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c2827tll c2827tlr (by decide +kernel) c2827tll_closed c2827tlr_closed
theorem c2827trl_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827trl.values = true := by
  decide +kernel
theorem c2827trr_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827trr.values = true := by
  decide +kernel
theorem c2827tr_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c2827trl c2827trr (by decide +kernel) c2827trl_closed c2827trr_closed
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c2827tl c2827tr (by decide +kernel) c2827tl_closed c2827tr_closed
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 19091843377
noncomputable def c2828tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x20c08f0cfc300c13033c0c00c0330003030c
noncomputable def c2828tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce00cfcce0f38fcef0380ce0f0800e3038cce
noncomputable def c2828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2828tll c2828tlr
noncomputable def c2828trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff300ffcf30fccff3fccc0f3f0cc3333ccccf3
noncomputable def c2828trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c2828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2828trl c2828trr
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2828t⟩
theorem c2828tll_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tll.values = true := by
  decide +kernel
theorem c2828tlr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tlr.values = true := by
  decide +kernel
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2828tll c2828tlr (by decide +kernel) c2828tll_closed c2828tlr_closed
theorem c2828trl_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828trl.values = true := by
  decide +kernel
theorem c2828trr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828trr.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2828trl c2828trr (by decide +kernel) c2828trl_closed c2828trr_closed
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 19091843397
noncomputable def c2829tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203043020308f0c00c03300c33f0c
noncomputable def c2829tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc33f0ccfce333bcce0f3bfce
noncomputable def c2829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2829tll c2829tlr
noncomputable def c2829trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30fc3f303cccf3f3ccff3
noncomputable def c2829trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c2829trl c2829trr
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2829t⟩
theorem c2829tll_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tll.values = true := by
  decide +kernel
theorem c2829tlr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tlr.values = true := by
  decide +kernel
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2829tll c2829tlr (by decide +kernel) c2829tll_closed c2829tlr_closed
theorem c2829trl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829trl.values = true := by
  decide +kernel
theorem c2829trr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829trr.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c2829trl c2829trr (by decide +kernel) c2829trl_closed c2829trr_closed
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 19091843457
noncomputable def c2830tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf01fc07f3c3007c01f0f033c00c003c30f0f3c
noncomputable def c2830tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3800e303bc0eff043023307cc13f043c2
noncomputable def c2830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2830tll c2830tlr
noncomputable def c2830trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcff3303cfcf33f3bfcefc38ccef33bc33
noncomputable def c2830trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff30ffc3f3cfccff
noncomputable def c2830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2830trl c2830trr
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2830t⟩
theorem c2830tll_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tll.values = true := by
  decide +kernel
theorem c2830tlr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tlr.values = true := by
  decide +kernel
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2830tll c2830tlr (by decide +kernel) c2830tll_closed c2830tlr_closed
theorem c2830trl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830trl.values = true := by
  decide +kernel
theorem c2830trr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830trr.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2830trl c2830trr (by decide +kernel) c2830trl_closed c2830trr_closed
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 19091843497
noncomputable def c2831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ff3bc330f38ccef338fce0c0bf3c030433c00c03303cf03c2
noncomputable def c2831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcfff0ffff330fc3f333cfcf33fccf3f
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2831t⟩
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  decide +kernel
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 19091843537
noncomputable def c2832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcfcf00fc33f033c00c00f00fc0f3c
noncomputable def c2832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3383c233383c13ff3ffc0304302
noncomputable def c2832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2832tll c2832tlr
noncomputable def c2832trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3f3ffcc0f3ff3bc33fccfcf3
noncomputable def c2832trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2832trl c2832trr
noncomputable def c2832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2832tl c2832tr
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2832t⟩
theorem c2832tll_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tll.values = true := by
  decide +kernel
theorem c2832tlr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tlr.values = true := by
  decide +kernel
theorem c2832tl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2832tll c2832tlr (by decide +kernel) c2832tll_closed c2832tlr_closed
theorem c2832trl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832trl.values = true := by
  decide +kernel
theorem c2832trr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832trr.values = true := by
  decide +kernel
theorem c2832tr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2832trl c2832trr (by decide +kernel) c2832trl_closed c2832trr_closed
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2832tl c2832tr (by decide +kernel) c2832tl_closed c2832tr_closed
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 19091843557
noncomputable def c2833tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce3c0cc03c20c33833ce003040cc1000c0033c03cf00302
noncomputable def c2833tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc333f0fcfc00ff3cfccfff33c3cc0cf33f3cc303f
noncomputable def c2833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c2833tl c2833tr
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2833t⟩
theorem c2833tl_closed : every (GhostNGram.checkLocal c2833M c2833S 2) c2833tl.values = true := by
  decide +kernel
theorem c2833tr_closed : every (GhostNGram.checkLocal c2833M c2833S 2) c2833tr.values = true := by
  decide +kernel
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 2) c2833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c2833tl c2833tr (by decide +kernel) c2833tl_closed c2833tr_closed
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 19091843577
noncomputable def c2834tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c203043020308f3c00c03300cf3f3c
noncomputable def c2834tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0ccfce333bcce0f3bfce
noncomputable def c2834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2834tll c2834tlr
noncomputable def c2834trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcc03f30fc3f303cccf3f3ccff3
noncomputable def c2834trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c2834trl c2834trr
noncomputable def c2834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2834tl c2834tr
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2834t⟩
theorem c2834tll_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tll.values = true := by
  decide +kernel
theorem c2834tlr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tlr.values = true := by
  decide +kernel
theorem c2834tl_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2834tll c2834tlr (by decide +kernel) c2834tll_closed c2834tlr_closed
theorem c2834trl_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834trl.values = true := by
  decide +kernel
theorem c2834trr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834trr.values = true := by
  decide +kernel
theorem c2834tr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c2834trl c2834trr (by decide +kernel) c2834trl_closed c2834trr_closed
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2834tl c2834tr (by decide +kernel) c2834tl_closed c2834tr_closed
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 19091843597
noncomputable def c2835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33fcccfce333bcceff380c10c08f3c00c033cfcf03c2
noncomputable def c2835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cffff3f3cc3f330fff3f
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2835t⟩
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tl.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tr.values = true := by
  decide +kernel
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 19095091217
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0333f0cc33ce0c3383cce0ff380f0d00c0800c1000c00c3000c3403c2
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc333f0c0fc3c3f0fcfcfcf33cfccf0f33fccc00f3033ccfff3
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 2) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 19107843257
noncomputable def c2837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c2330bcc23c08302cc0bf0230080c1c307c0c00c0c0cc007c02
noncomputable def c2837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffc3cfc3303cf03fc0cccfef3f80fe3f0bfc2c3f8c33
noncomputable def c2837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2837tl c2837tr
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2837t⟩
theorem c2837tl_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tl.values = true := by
  decide +kernel
theorem c2837tr_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tr.values = true := by
  decide +kernel
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2837tl c2837tr (by decide +kernel) c2837tl_closed c2837tr_closed
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 19107843277
noncomputable def c2838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0b3c20308f02fc0b0c20c0b0c1c00bc0c00c0c0c0307302
noncomputable def c2838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff00fc0f3c3ccc3f30cfcfe00cf0feff080fe33fbc33
noncomputable def c2838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2838tl c2838tr
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2838t⟩
theorem c2838tl_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tl.values = true := by
  decide +kernel
theorem c2838tr_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tr.values = true := by
  decide +kernel
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2838tl c2838tr (by decide +kernel) c2838tl_closed c2838tr_closed
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 19107843337
noncomputable def c2839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff33fbc3303cc0c10c08c0c00c000cf0303c2
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2839t⟩
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  decide +kernel
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
