import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c2771M : Machine 4 := unpackMachine4 6188949297
noncomputable def c2771tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c403f10c33330cc003c7c0f03c3c300f0000c000f0303c3f0f0
noncomputable def c2771tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f830feccff4f3fdfcff4f3f1fcfc433f130fc7c3f1ccfc433fd
noncomputable def c2771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c2771tll c2771tlr
noncomputable def c2771trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0033cfff8fffeffff8cffef3ff80ffe3c3fbf0fec3ff83ffe
noncomputable def c2771trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cffcf3fc0cf0cf3f33cf3c03ff00f3c0cf000f3003cc0cf
noncomputable def c2771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c2771trl c2771trr
noncomputable def c2771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c2771tl c2771tr
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2771t⟩
theorem c2771tll_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tll.values = true := by
  decide +kernel
theorem c2771tlr_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tlr.values = true := by
  decide +kernel
theorem c2771tl_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c2771tll c2771tlr (by decide +kernel) c2771tll_closed c2771tlr_closed
theorem c2771trl_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771trl.values = true := by
  decide +kernel
theorem c2771trr_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771trr.values = true := by
  decide +kernel
theorem c2771tr_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c2771trl c2771trr (by decide +kernel) c2771trl_closed c2771trr_closed
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c2771tl c2771tr (by decide +kernel) c2771tl_closed c2771tr_closed
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 11309765297
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300ff03c03330f8cfef0cc0f10fc400c00c00f03330c02
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 11310245297
noncomputable def c2773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03fc0ff0cccfe00cc00f30083f10008ccc00c00f003c4c3e
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2773t⟩
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  decide +kernel
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 11311365297
noncomputable def c2774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03fc0ff0ccc3e33f800f00c80f10fc40cc00c00f03330c32
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2774t⟩
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  decide +kernel
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 11311845297
noncomputable def c2775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff8c3e0cc8f323cf80f10fc4ccc00c03f03f30c32
noncomputable def c2775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cfff3f0cffc3c0cff33f00ff03fcf3fccc0f3ffcf30f
noncomputable def c2775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2775tl c2775tr
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2775t⟩
theorem c2775tl_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tl.values = true := by
  decide +kernel
theorem c2775tr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tr.values = true := by
  decide +kernel
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2775tl c2775tr (by decide +kernel) c2775tl_closed c2775tr_closed
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 12588805297
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc03cc0ff0cc03330cc00f30f80f10fc40cc00c00f03330cfe
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 24108965297
noncomputable def c2777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f1c030ccc00c00f0c3c3ccc
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc033f0cf03f30f8cfeffc4cc2f30bcfe
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2777t⟩
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tl.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 24109765297
noncomputable def c2778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83f13308ccc00c03f00c300f1
noncomputable def c2778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3f33ffbc3303cf03f
noncomputable def c2778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2778tl c2778tr
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2778t⟩
theorem c2778tl_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778tl.values = true := by
  decide +kernel
theorem c2778tr_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778tr.values = true := by
  decide +kernel
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2778tl c2778tr (by decide +kernel) c2778tl_closed c2778tr_closed
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 24110245297
noncomputable def c2779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfe3ff8c3e3308fc23cf80f10fc4ccc00c00f03f300c2
noncomputable def c2779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ffffff0ffccfff3ff3ff03ff0ffcf30ccff33ffcc33f
noncomputable def c2779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2779tl c2779tr
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2779t⟩
theorem c2779tl_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tl.values = true := by
  decide +kernel
theorem c2779tr_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779tr.values = true := by
  decide +kernel
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2779tl c2779tr (by decide +kernel) c2779tl_closed c2779tr_closed
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 24111365297
noncomputable def c2780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0fc4cf20fc83cc00c03f033300f1
noncomputable def c2780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fffc3f3ffbc33c0fc0ff
noncomputable def c2780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2780tl c2780tr
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2780t⟩
theorem c2780tl_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tl.values = true := by
  decide +kernel
theorem c2780tr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tr.values = true := by
  decide +kernel
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2780tl c2780tr (by decide +kernel) c2780tl_closed c2780tr_closed
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 24111845297
noncomputable def c2781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cf20fc80f100c03f033303f1
noncomputable def c2781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0fff03f3ffbc330fcfc3f
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2781t⟩
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tl.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tr.values = true := by
  decide +kernel
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 25388805297
noncomputable def c2782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3e33f8ffe0f300f100c03f033303f1
noncomputable def c2782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fcf03ff0fccff
noncomputable def c2782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2782tl c2782tr
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2782t⟩
theorem c2782tl_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tl.values = true := by
  decide +kernel
theorem c2782tr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tr.values = true := by
  decide +kernel
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2782tl c2782tr (by decide +kernel) c2782tl_closed c2782tr_closed
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 1068805337
noncomputable def c2783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf3ef0cff333f300f100c030c3330c3e
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2783t⟩
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  decide +kernel
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 2348813357
noncomputable def c2784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf1c3c0ccc00c303003c3ccc
noncomputable def c2784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfef3fbc33fc34c3effc430d3c37c3e
noncomputable def c2784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2784tl c2784tr
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2784t⟩
theorem c2784tl_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tl.values = true := by
  decide +kernel
theorem c2784tr_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tr.values = true := by
  decide +kernel
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2784tl c2784tr (by decide +kernel) c2784tl_closed c2784tr_closed
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 8748813357
noncomputable def c2785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0c34c3e33f80f10fc4c0c00c00f0333000d
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2785t⟩
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  decide +kernel
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 10028813357
noncomputable def c2786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f13fc40f133c7cf1c3c0ccc00c303003c3ccc
noncomputable def c2786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03fc3e33fbcfe3c37f0d3037c0d0c34c3e
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2786t⟩
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tl.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786tr.values = true := by
  decide +kernel
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 11308813357
noncomputable def c2787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc3e33fbc3303c43f100c00f0333030d
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2787t⟩
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  decide +kernel
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 12588813357
noncomputable def c2788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3333f8033003c3f10c34ccc00c00f003c4c3e
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2788t⟩
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  decide +kernel
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 18988813357
noncomputable def c2789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f10fc4ccc00c00f0c3c3ccc
noncomputable def c2789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfef0ccc3e0c34f0dfc34cfe
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2789t⟩
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tl.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tr.values = true := by
  decide +kernel
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 21548813357
noncomputable def c2790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3e33fbc3303c43f100c00f0333030d
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2790t⟩
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  decide +kernel
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 24108813357
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3e33fbc3303c43f100c00f0333030d
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 25388813357
noncomputable def c2792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0fc430d30f8ccc00c00f00fc00f1
noncomputable def c2792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2792tl c2792tr
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2792t⟩
theorem c2792tl_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tl.values = true := by
  decide +kernel
theorem c2792tr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tr.values = true := by
  decide +kernel
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2792tl c2792tr (by decide +kernel) c2792tl_closed c2792tr_closed
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 1068821357
noncomputable def c2793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc3303c4030333030d
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2793t⟩
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  decide +kernel
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 1068989357
noncomputable def c2794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c703103c70f13333ccc00c30300030031
noncomputable def c2794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf0c230fbc3efc34c020c3730d3c340c2
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2794t⟩
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tl.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tr.values = true := by
  decide +kernel
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 1069149357
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33300b30d00080c200340f1c3c403100c0cccc0c430d
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 1069309357
noncomputable def c2796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c430d3cc7f3103c7ccc0cc70cc00c00cc3333331
noncomputable def c2796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc03ec0f8c3ec308cc23c37f0d030bcc2
noncomputable def c2796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2796tl c2796tr
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2796t⟩
theorem c2796tl_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tl.values = true := by
  decide +kernel
theorem c2796tr_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tr.values = true := by
  decide +kernel
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2796tl c2796tr (by decide +kernel) c2796tl_closed c2796tr_closed
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 1069789357
noncomputable def c2797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf3303080f10c34ccc00c03303f303c2
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2797t⟩
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  decide +kernel
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 1070589357
noncomputable def c2798tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc3333c0c00c0c3030300cc
noncomputable def c2798tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303400dc0340f1ccc4f31fcc70f1
noncomputable def c2798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2798tll c2798tlr
noncomputable def c2798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3e30cfcf2c3c8cf200fb032c334032fc3430dcc34f0d03340f2
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2798t⟩
theorem c2798tll_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tll.values = true := by
  decide +kernel
theorem c2798tlr_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tlr.values = true := by
  decide +kernel
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2798tll c2798tlr (by decide +kernel) c2798tll_closed c2798tlr_closed
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tr.values = true := by
  decide +kernel
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 1070749357
noncomputable def c2799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03c70f13034c3100c0cccf333c31
noncomputable def c2799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0f230fbc323c37f0dc0c80f2
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2799t⟩
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tl.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tr.values = true := by
  decide +kernel
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 1070909357
noncomputable def c2800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3303c8c3e03c4030333030d
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2800t⟩
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  decide +kernel
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 1071709357
noncomputable def c2801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3f230f830d00c0ccc03c40f2
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2801t⟩
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  decide +kernel
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 6188837357
noncomputable def c2802tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf3333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c2802tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cdcf3730d3c37f0d3fc7ff1c3c43f1cfc430d
noncomputable def c2802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2802tll c2802tlr
noncomputable def c2802trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cc033c0cfc33f3f8ffeff34c3e33fbffe
noncomputable def c2802trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3f3cff03c0cfcfcc00fc03f0cf
noncomputable def c2802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2802trl c2802trr
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2802t⟩
theorem c2802tll_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tll.values = true := by
  decide +kernel
theorem c2802tlr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tlr.values = true := by
  decide +kernel
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2802tll c2802tlr (by decide +kernel) c2802tll_closed c2802tlr_closed
theorem c2802trl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trl.values = true := by
  decide +kernel
theorem c2802trr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trr.values = true := by
  decide +kernel
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2802trl c2802trr (by decide +kernel) c2802trl_closed c2802trr_closed
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 8748837357
noncomputable def c2803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e3cf800d03c43f10c34f0c33303f000c00f03030fcc
noncomputable def c2803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f0fcfff3fc3ff3303cfc333ff80330ccfcf3
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2803t⟩
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tl.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tr.values = true := by
  decide +kernel
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 11308837357
noncomputable def c2804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0fc430d30f8fcc00c03f033300f1
noncomputable def c2804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfffcfc0ff33fcf33ffbc3303cc3f3
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2804t⟩
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tl.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tr.values = true := by
  decide +kernel
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 12588837357
noncomputable def c2805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe00ccf3e0c34c3e33f8fcc03c43f000c00f033303f1
noncomputable def c2805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fff3003fcf3fccc0f30fccc0f
noncomputable def c2805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2805tl c2805tr
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2805t⟩
theorem c2805tl_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tl.values = true := by
  decide +kernel
theorem c2805tr_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tr.values = true := by
  decide +kernel
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2805tl c2805tr (by decide +kernel) c2805tl_closed c2805tr_closed
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 15148837357
noncomputable def c2806tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cccf030cccffc33f03fc0c0cf3c30f033c3c3000c0c3003c03f0
noncomputable def c2806tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc34f0df03700d303430dffc73f13fc70f1ff300f10fc400d
noncomputable def c2806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2806tll c2806tlr
noncomputable def c2806trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff8033f3f8c3e33f8ffe3f343cdcf34ccd03370cdf337fcd
noncomputable def c2806trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfffffff3fc0ffc3fc3ffc0ff3f300ff0f3f0cc0f30fcfc3f
noncomputable def c2806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2806trl c2806trr
noncomputable def c2806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2806tl c2806tr
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2806t⟩
theorem c2806tll_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tll.values = true := by
  decide +kernel
theorem c2806tlr_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tlr.values = true := by
  decide +kernel
theorem c2806tl_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2806tll c2806tlr (by decide +kernel) c2806tll_closed c2806tlr_closed
theorem c2806trl_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806trl.values = true := by
  decide +kernel
theorem c2806trr_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806trr.values = true := by
  decide +kernel
theorem c2806tr_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2806trl c2806trr (by decide +kernel) c2806trl_closed c2806trr_closed
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2806tl c2806tr (by decide +kernel) c2806tl_closed c2806tr_closed
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 16428837357
noncomputable def c2807tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c430cc30fc3c3f0cc333f0f000fc330f0000c030f03c3c303f0
noncomputable def c2807tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc37030d0c037300dfc0373ff13ffc7cff1c3fc4cff10ffc7fff1
noncomputable def c2807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2807tll c2807tlr
noncomputable def c2807trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffb33fe3cf37f3cd0c0fbc3cd0cf3703cdf0c3403cd30f3733cd
noncomputable def c2807trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0ffc03fcc0fff03fc00f3c03cfc033fcff8c0333c0cc00ff
noncomputable def c2807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c2807trl c2807trr
noncomputable def c2807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c2807tl c2807tr
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2807t⟩
theorem c2807tll_closed : every (GhostNGram.checkLocal c2807M c2807S 2) c2807tll.values = true := by
  decide +kernel
theorem c2807tlr_closed : every (GhostNGram.checkLocal c2807M c2807S 2) c2807tlr.values = true := by
  decide +kernel
theorem c2807tl_closed : every (GhostNGram.checkLocal c2807M c2807S 2) c2807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2807tll c2807tlr (by decide +kernel) c2807tll_closed c2807tlr_closed
theorem c2807trl_closed : every (GhostNGram.checkLocal c2807M c2807S 2) c2807trl.values = true := by
  decide +kernel
theorem c2807trr_closed : every (GhostNGram.checkLocal c2807M c2807S 2) c2807trr.values = true := by
  decide +kernel
theorem c2807tr_closed : every (GhostNGram.checkLocal c2807M c2807S 2) c2807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c2807trl c2807trr (by decide +kernel) c2807trl_closed c2807trr_closed
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 2) c2807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c2807tl c2807tr (by decide +kernel) c2807tl_closed c2807tr_closed
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 18988837357
noncomputable def c2808tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ccc03c70f13fc3ff000c03f0cfc0ccc
noncomputable def c2808tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdfc343cdcf3730d3fc7ff10c34f0d
noncomputable def c2808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2808tll c2808tlr
noncomputable def c2808trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f33ffbffe30f8cfef3fbc33
noncomputable def c2808trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfff0fc0ffc3ffcff
noncomputable def c2808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2808trl c2808trr
noncomputable def c2808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2808tl c2808tr
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2808t⟩
theorem c2808tll_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tll.values = true := by
  decide +kernel
theorem c2808tlr_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tlr.values = true := by
  decide +kernel
theorem c2808tl_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2808tll c2808tlr (by decide +kernel) c2808tll_closed c2808tlr_closed
theorem c2808trl_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808trl.values = true := by
  decide +kernel
theorem c2808trr_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808trr.values = true := by
  decide +kernel
theorem c2808tr_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2808trl c2808trr (by decide +kernel) c2808trl_closed c2808trr_closed
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2808tl c2808tr (by decide +kernel) c2808tl_closed c2808tr_closed
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 21548837357
noncomputable def c2809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fc0f33ffbc330fccc3e0fc430d3f300300fc0ccc03c4cfe
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2809t⟩
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  decide +kernel
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 22828837357
noncomputable def c2810tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f3300f133c7ff000c03f03fc0ccc
noncomputable def c2810tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f34f0d3fc7ff10c37f0d
noncomputable def c2810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2810tll c2810tlr
noncomputable def c2810trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fffbc3303cfcfe30fbc3e33f8ffe
noncomputable def c2810trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ffcffc0ffcfcf03ff0ff0ff
noncomputable def c2810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2810trl c2810trr
noncomputable def c2810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2810tl c2810tr
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2810t⟩
theorem c2810tll_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tll.values = true := by
  decide +kernel
theorem c2810tlr_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tlr.values = true := by
  decide +kernel
theorem c2810tl_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2810tll c2810tlr (by decide +kernel) c2810tll_closed c2810tlr_closed
theorem c2810trl_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810trl.values = true := by
  decide +kernel
theorem c2810trr_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810trr.values = true := by
  decide +kernel
theorem c2810tr_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2810trl c2810trr (by decide +kernel) c2810trl_closed c2810trr_closed
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2810tl c2810tr (by decide +kernel) c2810tl_closed c2810tr_closed
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 24108837357
noncomputable def c2811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff03ccffef0cc3f330f83f10c34ccc00c03f003c4cfe
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2811t⟩
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  decide +kernel
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 25388837357
noncomputable def c2812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe0c34c3e33f80f100c03f033303f1
noncomputable def c2812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff03cc3f3f0ffcff
noncomputable def c2812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2812tl c2812tr
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2812t⟩
theorem c2812tl_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tl.values = true := by
  decide +kernel
theorem c2812tr_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tr.values = true := by
  decide +kernel
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2812tl c2812tr (by decide +kernel) c2812tl_closed c2812tr_closed
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 1068853357
noncomputable def c2813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf3ef0cff3303c430d00c0ccc3f30c3e
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2813t⟩
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  decide +kernel
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 1069181357
noncomputable def c2814tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c4fc31ff0c400f1030c43c31000c030cccc3333c31
noncomputable def c2814tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf033fcc08303ecc0f8330200c34c30df0c34f302
noncomputable def c2814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c2814tl c2814tr
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2814t⟩
theorem c2814tl_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tl.values = true := by
  decide +kernel
theorem c2814tr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tr.values = true := by
  decide +kernel
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c2814tl c2814tr (by decide +kernel) c2814tl_closed c2814tr_closed
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 1069341357
noncomputable def c2815tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc31f30c730cc030c70c3130333c0cc000c000ccc033030cc
noncomputable def c2815tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331fccc7c3310ccc7333100cc70331cf0c4fc31ff0c4c331
noncomputable def c2815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c2815tll c2815tlr
noncomputable def c2815trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c2f030b33023cc0bf30230c37c30dc03c4030dc0c343302
noncomputable def c2815trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc303e0c0cf3033c00f8c03ecc308f0c2fc30bc03e
noncomputable def c2815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c2815trl c2815trr
noncomputable def c2815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2815tl c2815tr
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2815t⟩
theorem c2815tll_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tll.values = true := by
  decide +kernel
theorem c2815tlr_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tlr.values = true := by
  decide +kernel
theorem c2815tl_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c2815tll c2815tlr (by decide +kernel) c2815tll_closed c2815tlr_closed
theorem c2815trl_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815trl.values = true := by
  decide +kernel
theorem c2815trr_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815trr.values = true := by
  decide +kernel
theorem c2815tr_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c2815trl c2815trr (by decide +kernel) c2815trl_closed c2815trr_closed
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2815tl c2815tr (by decide +kernel) c2815tl_closed c2815tr_closed
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 1070781357
noncomputable def c2816tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d18540001e8c2810001264985400051926157c56001e9700000003281000000006000028007a242c56001e970000324c281
noncomputable def c2816tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c5e7a32514b17b24c9457c5ec9325140029e8c945016346498f62f8d19263d8be203d18b4058c99263d8be326498f4002b24c945
noncomputable def c2816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23757538861) c2816tll c2816tlr
noncomputable def c2816trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb264a2c8002800048e2c560002e79f158000b9e8be27a31f2405880075d10162c931f262f8b24c7c901627a31f262f880075d1
noncomputable def c2816trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22bb80003832c5e03d22c9f1780f48b201520000e0df17d1928b27c5f264a2c8002d1928b22c5f464a2c800280f48b2
noncomputable def c2816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762299623602) c2816trl c2816trr
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136644045125) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3d28c949923d18c9300038000), (unpackWindows 8 3 5 0x8be202c5f17962f7c5658ac0028000), c2816t⟩
theorem c2816tll_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tll.values = true := by
  decide +kernel
theorem c2816tlr_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tlr.values = true := by
  decide +kernel
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23757538861) c2816tll c2816tlr (by decide +kernel) c2816tll_closed c2816tlr_closed
theorem c2816trl_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816trl.values = true := by
  decide +kernel
theorem c2816trr_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816trr.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762299623602) c2816trl c2816trr (by decide +kernel) c2816trl_closed c2816trr_closed
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136644045125) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 1070941357
noncomputable def c2817tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf2615015e03ca0b40001e4c281000108418540004a106157bd6001e55000000032810000000060000280079242bd6001e550000420c281
noncomputable def c2817tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29e5083d015e79420f4057ca1083d2bdf28420f5ef7ca1083d2bdf08420f5ef7c21083d7bde03ca0b4002c21083d015f08420f4002ca1083d
noncomputable def c2817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753633536045) c2817tll c2817tlr
noncomputable def c2817trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ef7c2107c2015f2841f0800280f27b2015f0841f08af7c2107c27bd60002a78002c2107b27bde79420f4002800048e2bd60002a78002ca107b2
noncomputable def c2817trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7aea0000e0c05780075ca7bde001d72805480003837bde7941f08af780f27c27bdf2841f080579e507c22bde7941f09ef780f27c2
noncomputable def c2817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753710204866) c2817trl c2817trr
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753664329789) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x791e50942108400038000), (unpackWindows 7 3 5 0xf7bcaf780af7bd657ac0028000), c2817t⟩
theorem c2817tll_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817tll.values = true := by
  decide +kernel
theorem c2817tlr_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817tlr.values = true := by
  decide +kernel
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753633536045) c2817tll c2817tlr (by decide +kernel) c2817tll_closed c2817tlr_closed
theorem c2817trl_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817trl.values = true := by
  decide +kernel
theorem c2817trr_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817trr.values = true := by
  decide +kernel
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753710204866) c2817trl c2817trr (by decide +kernel) c2817trl_closed c2817trr_closed
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753664329789) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 1071101357
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf3330c80f10c34fcc00c0ccc00c4f32
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 1069029357
noncomputable def c2819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccc0f10c34ccc00c03303f30002
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2819t⟩
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  decide +kernel
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 1069189357
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d30cc400f130034c031000c030cccc3300331
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0330c30b30c20c0f83c020c00b30020300b3c02
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 1069349357
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc340c023ccc7f331003c430cc00cc4c0cc000c000ccf03303331
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330333c0cfc03e0c0f83033fc308003e0030830c23c308c03e
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 770) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 2) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 770) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 1069829357
noncomputable def c2822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fccc30d0008fcc00c0ccc03c4c3e
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2822t⟩
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  decide +kernel
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 1070789357
noncomputable def c2823tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30d0cc34f30dfc03400f13c034030d00cc43ccc3f330f0cc000c030cc033303331
noncomputable def c2823tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cccff333fc0ccfc3e3c0cc3333030f8303e3c0f83cf20c3c8f0f23f3c83c3e
noncomputable def c2823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c2823tl c2823tr
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c2823t⟩
theorem c2823tl_closed : every (GhostNGram.checkLocal c2823M c2823S 2) c2823tl.values = true := by
  decide +kernel
theorem c2823tr_closed : every (GhostNGram.checkLocal c2823M c2823S 2) c2823tr.values = true := by
  decide +kernel
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 2) c2823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c2823tl c2823tr (by decide +kernel) c2823tl_closed c2823tr_closed
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 1070949357
noncomputable def c2824tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32813cda04bf5d0f36a5efd743cdaf7bf5d0003bf55d64000000006000028009d2c000e9d57590f368009d74
noncomputable def c2824tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3cda0003a980005756382000a0001638079bdfab350001aaeac74079813ab3501e697eacd40002750382
noncomputable def c2824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1288213) c2824tll c2824tlr
noncomputable def c2824trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x79bf556ea000faaea76807980096ea01e69d55ba8f36a5faed6000e9d5b338003bf56cce3cda04ebb58f36bdfaed6
noncomputable def c2824trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9b7af7bdfae6de812f7eb9b7a97bdfac07cbdfaadb9b7a000120c07c813aadb01f297eab6e6de80097eb
noncomputable def c2824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232643) c2824trl c2824trr
noncomputable def c2824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940812738) c2824tl c2824tr
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1aae9efd25fa0274fd553aabdef4bde04bc0048000), (unpackWindows 5 3 5 0xf33cda001c0028000), c2824t⟩
theorem c2824tll_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tll.values = true := by
  decide +kernel
theorem c2824tlr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tlr.values = true := by
  decide +kernel
theorem c2824tl_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1288213) c2824tll c2824tlr (by decide +kernel) c2824tll_closed c2824tlr_closed
theorem c2824trl_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824trl.values = true := by
  decide +kernel
theorem c2824trr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824trr.values = true := by
  decide +kernel
theorem c2824tr_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232643) c2824trl c2824trr (by decide +kernel) c2824trl_closed c2824trr_closed
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 2) c2824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940812738) c2824tl c2824tr (by decide +kernel) c2824tl_closed c2824tr_closed
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 1071589357
noncomputable def c2825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fccc30d00c8fcc00c0ccc03c4c3e
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2825t⟩
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  decide +kernel
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 1071749357
noncomputable def c2826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf3303c830d00c8fcc00c0ccc03c43f2
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2826t⟩
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  decide +kernel
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 2348877357
noncomputable def c2827tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x71d728b0016875ca2c0a9cad6b9240032b5ae49005cad6b9242a6c03ca2c000c9d6b924017275ae49000280079240000000060000049871802a7203ae490a9c9d6b924
noncomputable def c2827tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d72665000ab5c9994054ae51cd9000ab9473440549e51cd9015275c999400030e3281000003c9854a9b2d728b0001cb5ca2c005a2d728b00000000ca040002e51cb9
noncomputable def c2827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728833140912) c2827tll c2827tlr
noncomputable def c2827trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e4c3830000b931c5c05480003830172b5c9318a9cad724c600007930e0c05c9d724c62a7275c9318a9c80f24c6000a0001238002c98748e003275c931800cad724c6
noncomputable def c2827trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e52b5ad72d394ad6b5cb2e5275ad72d3949d6b5cb0652b5ad72cb9480eb5cb4e5203ad72d39480075cb0152b932c7c002ae4ca27065203ad72c1949d6b5cb
noncomputable def c2827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22714567455) c2827trl c2827trr
noncomputable def c2827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22730450533) c2827tl c2827tr
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb5c8eb900f25c9879316b59d6b01d7261c0038000), (unpackWindows 6 3 5 0xa9c80b9003202a40028000), c2827t⟩
theorem c2827tll_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tll.values = true := by
  decide +kernel
theorem c2827tlr_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tlr.values = true := by
  decide +kernel
theorem c2827tl_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728833140912) c2827tll c2827tlr (by decide +kernel) c2827tll_closed c2827tlr_closed
theorem c2827trl_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827trl.values = true := by
  decide +kernel
theorem c2827trr_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827trr.values = true := by
  decide +kernel
theorem c2827tr_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22714567455) c2827trl c2827trr (by decide +kernel) c2827trl_closed c2827trr_closed
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22730450533) c2827tl c2827tr (by decide +kernel) c2827tl_closed c2827tr_closed
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 6188877357
noncomputable def c2828tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf0fc3c00cf0c33c3c0f0000c000f0c03c0f0f0
noncomputable def c2828tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f0fc0f3f0fcfc003f0cf3c0fcf0ff3c303f0
noncomputable def c2828tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c2828tllll c2828tlllr
noncomputable def c2828tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c330fff0f3fc03ff0cffc3fff0
noncomputable def c2828tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f100fc703f1f0fc400f1cf330fcccff33300f1
noncomputable def c2828tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c2828tllrl c2828tllrr
noncomputable def c2828tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c2828tlll c2828tllr
noncomputable def c2828tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330d00c37030df0c34fff103fc70ff1f3fc7fff1
noncomputable def c2828tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cd0cf3733cd3cf3703cd3cc37f30d00f37c3cd
noncomputable def c2828tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c2828tlrll c2828tlrlr
noncomputable def c2828tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fefff34303e0f0fb3fcdc3f37cfcd0ff34ffcd
noncomputable def c2828tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ffeccffbf3fe0fffbfcfefc3f83cfecf3f833fe
noncomputable def c2828tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c2828tlrrl c2828tlrrr
noncomputable def c2828tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2828tlrl c2828tlrr
noncomputable def c2828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c2828tll c2828tlr
noncomputable def c2828trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc33c30cfcc333f0ccf033000cf0033f00cc0c33
noncomputable def c2828trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff33c3ccccf33f3cccf333c0cccc333f0ccc0f33
noncomputable def c2828trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c2828trlll c2828trllr
noncomputable def c2828trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3f33cc03f3c0fcc0cf3003cf00f3f03cf0cf3
noncomputable def c2828trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00fc003fc00f3c03fcff303fcf0ff333fcc000f
noncomputable def c2828trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c2828trlrl c2828trlrr
noncomputable def c2828trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c2828trll c2828trlr
noncomputable def c2828trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30fff03c030fc0c3f3c0fc303fcc0f0f03cfc0f
noncomputable def c2828trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcfc3cff0fffc3fcf0ffcc3c0f0fc3c3c3f0f
noncomputable def c2828trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62223) c2828trrll c2828trrlr
noncomputable def c2828trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff333cfccfff33c0ccff033cf0cffc33f0ccf
noncomputable def c2828trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3fcfcf3ff3c0fcff0f3cf3cffcf3f0fcf
noncomputable def c2828trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197583) c2828trrrl c2828trrrr
noncomputable def c2828trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196815) c2828trrl c2828trrr
noncomputable def c2828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3087) c2828trl c2828trr
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fcc00), c2828t⟩
theorem c2828tllll_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tllll.values = true := by
  decide +kernel
theorem c2828tlllr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tlllr.values = true := by
  decide +kernel
theorem c2828tlll_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c2828tllll c2828tlllr (by decide +kernel) c2828tllll_closed c2828tlllr_closed
theorem c2828tllrl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tllrl.values = true := by
  decide +kernel
theorem c2828tllrr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tllrr.values = true := by
  decide +kernel
theorem c2828tllr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c2828tllrl c2828tllrr (by decide +kernel) c2828tllrl_closed c2828tllrr_closed
theorem c2828tll_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c2828tlll c2828tllr (by decide +kernel) c2828tlll_closed c2828tllr_closed
theorem c2828tlrll_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tlrll.values = true := by
  decide +kernel
theorem c2828tlrlr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tlrlr.values = true := by
  decide +kernel
theorem c2828tlrl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c2828tlrll c2828tlrlr (by decide +kernel) c2828tlrll_closed c2828tlrlr_closed
theorem c2828tlrrl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tlrrl.values = true := by
  decide +kernel
theorem c2828tlrrr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tlrrr.values = true := by
  decide +kernel
theorem c2828tlrr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c2828tlrrl c2828tlrrr (by decide +kernel) c2828tlrrl_closed c2828tlrrr_closed
theorem c2828tlr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2828tlrl c2828tlrr (by decide +kernel) c2828tlrl_closed c2828tlrr_closed
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c2828tll c2828tlr (by decide +kernel) c2828tll_closed c2828tlr_closed
theorem c2828trlll_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trlll.values = true := by
  decide +kernel
theorem c2828trllr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trllr.values = true := by
  decide +kernel
theorem c2828trll_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c2828trlll c2828trllr (by decide +kernel) c2828trlll_closed c2828trllr_closed
theorem c2828trlrl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trlrl.values = true := by
  decide +kernel
theorem c2828trlrr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trlrr.values = true := by
  decide +kernel
theorem c2828trlr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c2828trlrl c2828trlrr (by decide +kernel) c2828trlrl_closed c2828trlrr_closed
theorem c2828trl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c2828trll c2828trlr (by decide +kernel) c2828trll_closed c2828trlr_closed
theorem c2828trrll_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trrll.values = true := by
  decide +kernel
theorem c2828trrlr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trrlr.values = true := by
  decide +kernel
theorem c2828trrl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62223) c2828trrll c2828trrlr (by decide +kernel) c2828trrll_closed c2828trrlr_closed
theorem c2828trrrl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trrrl.values = true := by
  decide +kernel
theorem c2828trrrr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trrrr.values = true := by
  decide +kernel
theorem c2828trrr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197583) c2828trrrl c2828trrrr (by decide +kernel) c2828trrrl_closed c2828trrrr_closed
theorem c2828trr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196815) c2828trrl c2828trrr (by decide +kernel) c2828trrl_closed c2828trrr_closed
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3087) c2828trl c2828trr (by decide +kernel) c2828trl_closed c2828trr_closed
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 8748877357
noncomputable def c2829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d30f80f10fc400d3c30ccc00c00f03030fcc
noncomputable def c2829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0ff0cff3333f8ffe00cfcf3
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2829t⟩
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tl.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tr.values = true := by
  decide +kernel
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 11308877357
noncomputable def c2830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f830d30f8f3e3f300f100c00f033303f1
noncomputable def c2830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcf300cfc33fccfff3
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2830t⟩
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tl.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830tr.values = true := by
  decide +kernel
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 12588877357
noncomputable def c2831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe3ff830d30f8f3e3f300f100c00f033303f1
noncomputable def c2831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2831t⟩
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  decide +kernel
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 15148877357
noncomputable def c2832tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff0f030cf0f3c0ff03cc3f3000c0c30f0c00f0
noncomputable def c2832tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0dfc34c0df03430dff300f13333ccc3f303f1
noncomputable def c2832tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c2832tll c2832tlr
noncomputable def c2832trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f0ccf3e33f8ffe3f37fcd3337ccd0f34c3e
noncomputable def c2832trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc33f3cfff3f00fcc3ffccfcf3ffcfc3f
noncomputable def c2832tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2832trl c2832trr
noncomputable def c2832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2832tl c2832tr
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2832t⟩
theorem c2832tll_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tll.values = true := by
  decide +kernel
theorem c2832tlr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tlr.values = true := by
  decide +kernel
theorem c2832tl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c2832tll c2832tlr (by decide +kernel) c2832tll_closed c2832tlr_closed
theorem c2832trl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832trl.values = true := by
  decide +kernel
theorem c2832trr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832trr.values = true := by
  decide +kernel
theorem c2832tr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2832trl c2832trr (by decide +kernel) c2832trl_closed c2832trr_closed
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2832tl c2832tr (by decide +kernel) c2832tl_closed c2832tr_closed
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 21548877357
noncomputable def c2833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f830d30f8f3e3f300f100c00f033303f1
noncomputable def c2833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf300cfc33fccfff3
noncomputable def c2833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2833tl c2833tr
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2833t⟩
theorem c2833tl_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tl.values = true := by
  decide +kernel
theorem c2833tr_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tr.values = true := by
  decide +kernel
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2833tl c2833tr (by decide +kernel) c2833tl_closed c2833tr_closed
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 22828877357
noncomputable def c2834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e3cf830d3334fcd3f300f100c00f033303f1
noncomputable def c2834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f0cfff3ffccfcf33ff8033f0cfff3
noncomputable def c2834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2834tl c2834tr
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2834t⟩
theorem c2834tl_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tl.values = true := by
  decide +kernel
theorem c2834tr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tr.values = true := by
  decide +kernel
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2834tl c2834tr (by decide +kernel) c2834tl_closed c2834tr_closed
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 24108877357
noncomputable def c2835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f830d30f8f3e3f300f100c00f033303f1
noncomputable def c2835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf300cfc33fccfff3
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2835t⟩
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tl.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tr.values = true := by
  decide +kernel
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 25388877357
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe0c34c3e3cf8fcc03c43f000c00f033303f1
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffff3f0ffcf3f0cff330fcff3f
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 1068893357
noncomputable def c2837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc3fd30f80f100c0cf0333033d
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2837t⟩
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  decide +kernel
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 1068901357
noncomputable def c2838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc333cf7f3d30f8cf1f3c7ccc00c0ccc03c433d
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2838t⟩
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  decide +kernel
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 1069069357
noncomputable def c2839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c7c3103c4ccc00c3030c033ccc
noncomputable def c2839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f308c3ef0fbc020cf4f3dfcf4cc2
noncomputable def c2839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2839tl c2839tr
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2839t⟩
theorem c2839tl_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tl.values = true := by
  decide +kernel
theorem c2839tr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tr.values = true := by
  decide +kernel
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2839tl c2839tr (by decide +kernel) c2839tl_closed c2839tr_closed
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 1069229357
noncomputable def c2840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc33ccf4c02330b0f1c0f703100c0ccc03c433d
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2840t⟩
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  decide +kernel
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 1069389357
noncomputable def c2841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c73313cc7f313333ccc00c00ccc330331
noncomputable def c2841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf03e30f8c33fcf4cc20cf733d3cf7cc2
noncomputable def c2841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2841tl c2841tr
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2841t⟩
theorem c2841tl_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tl.values = true := by
  decide +kernel
theorem c2841tr_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841tr.values = true := by
  decide +kernel
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2841tl c2841tr (by decide +kernel) c2841tl_closed c2841tr_closed
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 1070669357
noncomputable def c2842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d03c4c3df0f4ccc00c3c30f033ccc
noncomputable def c2842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3c8c3ef0fbc32fcf4cfdf3f4cf2
noncomputable def c2842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2842tl c2842tr
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2842t⟩
theorem c2842tl_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tl.values = true := by
  decide +kernel
theorem c2842tr_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842tr.values = true := by
  decide +kernel
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2842tl c2842tr (by decide +kernel) c2842tl_closed c2842tr_closed
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 1070829357
noncomputable def c2843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3333cbf3df0cbcf20cf40f1f0f7ccc00c0cccf0c4f3d
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2843t⟩
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  decide +kernel
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 1070989357
noncomputable def c2844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc3333cbcf230f833d3cf7ccc00c0ccc03c7f3d
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2844t⟩
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  decide +kernel
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 1069077357
noncomputable def c2845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc7c31ff30c310cc73ccf3303ccc330030c0c300c3330fcc
noncomputable def c2845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcfc3330fbc3e33ccfc2330bcc2fcf7cf10cf4f3df00bfc2
noncomputable def c2845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2845tl c2845tr
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2845t⟩
theorem c2845tl_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tl.values = true := by
  decide +kernel
theorem c2845tr_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845tr.values = true := by
  decide +kernel
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2845tl c2845tr (by decide +kernel) c2845tl_closed c2845tr_closed
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 1070677357
noncomputable def c2846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7fcc0cc40f1f3303cc00c3c0c3330fcc
noncomputable def c2846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccc3e3cf4cf23fcbc33
noncomputable def c2846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2846tl c2846tr
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2846t⟩
theorem c2846tl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tl.values = true := by
  decide +kernel
theorem c2846tr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tr.values = true := by
  decide +kernel
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2846tl c2846tr (by decide +kernel) c2846tl_closed c2846tr_closed
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 2348933357
noncomputable def c2847tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad836090a9ab60d824000a7836090a9a9e0d824aa6a783609000280078242a6a001e0900001e0d18000000000602a9900001800000d834602a9a8007824
noncomputable def c2847tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x41b0695015203aeae400000032810001068ca0400000f0695aa5c7835700a97360d5c02a5c001d702a9700075c02a5c7835702a97360d5c0
noncomputable def c2847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927747979300) c2847tll c2847tlr
noncomputable def c2847trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad835238a9a80074ae000a000123aa9a800048e000a783523935480f06d5015306c1b553548003ac9015306aeae5354c1abab9015203c1b55354c1b06d5
noncomputable def c2847trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54c1b07374d5306c1cdd354800091f015203c1cdd35480f0737aa6ad8352b805480003832a6a78352baa9a9e0d4ae2a6ad8352b93548000383
noncomputable def c2847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927691330734) c2847trl c2847trr
noncomputable def c2847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328353819321) c2847tl c2847tr
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x20d800f06c1a78340038000), (unpackWindows 6 3 5 0x2a9a95354d5202a40028000), c2847t⟩
theorem c2847tll_closed : every (GhostNGram.checkLocal c2847M c2847S 2) c2847tll.values = true := by
  decide +kernel
theorem c2847tlr_closed : every (GhostNGram.checkLocal c2847M c2847S 2) c2847tlr.values = true := by
  decide +kernel
theorem c2847tl_closed : every (GhostNGram.checkLocal c2847M c2847S 2) c2847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927747979300) c2847tll c2847tlr (by decide +kernel) c2847tll_closed c2847tlr_closed
theorem c2847trl_closed : every (GhostNGram.checkLocal c2847M c2847S 2) c2847trl.values = true := by
  decide +kernel
theorem c2847trr_closed : every (GhostNGram.checkLocal c2847M c2847S 2) c2847trr.values = true := by
  decide +kernel
theorem c2847tr_closed : every (GhostNGram.checkLocal c2847M c2847S 2) c2847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927691330734) c2847trl c2847trr (by decide +kernel) c2847trl_closed c2847trr_closed
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 2) c2847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328353819321) c2847tl c2847tr (by decide +kernel) c2847tl_closed c2847tr_closed
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 8748933357
noncomputable def c2848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d30f80f10fc403d3c30ccc00c00f03030fcc
noncomputable def c2848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333f8ffef0cfff3
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2848t⟩
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tl.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tr.values = true := by
  decide +kernel
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 11308933357
noncomputable def c2849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0fc433d30f8fcc00c00f033300f1
noncomputable def c2849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcf33ffbc33fccfff3
noncomputable def c2849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2849tl c2849tr
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2849t⟩
theorem c2849tl_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tl.values = true := by
  decide +kernel
theorem c2849tr_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tr.values = true := by
  decide +kernel
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2849tl c2849tr (by decide +kernel) c2849tl_closed c2849tr_closed
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 12588933357
noncomputable def c2850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe3ff833d30f8f3e3f300f100c00f033303f1
noncomputable def c2850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c2850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2850tl c2850tr
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2850t⟩
theorem c2850tl_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tl.values = true := by
  decide +kernel
theorem c2850tr_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tr.values = true := by
  decide +kernel
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2850tl c2850tr (by decide +kernel) c2850tl_closed c2850tr_closed
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 15148933357
noncomputable def c2851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c403f10c33033cc0ff33fcf0fcfc3f0f0000c3f030033c3fff0
noncomputable def c2851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33f3fcfc3cfe3c0ccf03f3fff4303e03cf4f0fd3cff430fe
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2851t⟩
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 2) c2851tl.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 2) c2851tr.values = true := by
  decide +kernel
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 2) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 21548933357
noncomputable def c2852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0fc433d30f8fcc00c00f033300f1
noncomputable def c2852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf33ffbc33fccfff3
noncomputable def c2852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2852tl c2852tr
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2852t⟩
theorem c2852tl_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tl.values = true := by
  decide +kernel
theorem c2852tr_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tr.values = true := by
  decide +kernel
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2852tl c2852tr (by decide +kernel) c2852tl_closed c2852tr_closed
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 24108933357
noncomputable def c2853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e0fc433d30f8fcc00c00f033300f1
noncomputable def c2853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3ffcf33ffbc33fccfff3
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2853t⟩
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tl.values = true := by
  decide +kernel
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tr.values = true := by
  decide +kernel
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 25388933357
noncomputable def c2854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe0cf4c3e3cf8fcc03c43f000c00f033303f1
noncomputable def c2854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffffcfc3ffccfcf30fcff3f
noncomputable def c2854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2854tl c2854tr
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2854t⟩
theorem c2854tl_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854tl.values = true := by
  decide +kernel
theorem c2854tr_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854tr.values = true := by
  decide +kernel
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2854tl c2854tr (by decide +kernel) c2854tl_closed c2854tr_closed
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 1068941357
noncomputable def c2855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf3ef0cff3303c433d00c0ccc3f30c3e
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2855t⟩
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  decide +kernel
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 1069269357
noncomputable def c2856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccc03d0cf4fcc00c0ccc03c40c2
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2856t⟩
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  decide +kernel
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 1069909357
noncomputable def c2857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccc0f10cf4ccc00c03303f300c2
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2857t⟩
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  decide +kernel
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 1070069357
noncomputable def c2858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf8fc230fbc3303080f10cf4fcc00c0ccc0cc4cc2
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2858t⟩
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  decide +kernel
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 1070229357
noncomputable def c2859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf330c0833d0008fcc00c0ccc03c40c2
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2859t⟩
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  decide +kernel
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 1070709357
noncomputable def c2860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33cf80f230fbc3300f4fcc03c4f0c00c0c0c333033d
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2860t⟩
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  decide +kernel
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 1071029357
noncomputable def c2861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33cfbc33fccc33d03c8fcc00c0ccc03c4c3e
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2861t⟩
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  decide +kernel
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 1071829357
noncomputable def c2862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccc33d03c8fcc00c0ccc03c43f2
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2862t⟩
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  decide +kernel
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 3628957357
noncomputable def c2863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33d03fc7c03d00cf433cc000c003f00c33000f1
noncomputable def c2863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccf033ccfcf33c33cf033f3cf4303e0cff8f0f3
noncomputable def c2863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c2863tl c2863tr
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2863t⟩
theorem c2863tl_closed : every (GhostNGram.checkLocal c2863M c2863S 2) c2863tl.values = true := by
  decide +kernel
theorem c2863tr_closed : every (GhostNGram.checkLocal c2863M c2863S 2) c2863tr.values = true := by
  decide +kernel
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 2) c2863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c2863tl c2863tr (by decide +kernel) c2863tl_closed c2863tr_closed
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 6188957357
noncomputable def c2864tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3ce3281000003d1e57a9c0007de08494001f780a9c0007de00000000ca07a9c00eddc84f52001f7800028007a240000000060000051e71802a7003b77225d48007de0
noncomputable def c2864tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d1e748e2a7a001d3ba5d49dbbee1015276efb853d49dbbee1000a000123805480fbee14f5203efb8530900fbea9ea7a03eee9612e80fbba5942403efaa65d480fbee1
noncomputable def c2864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729742818213) c2864tll c2864tlr
noncomputable def c2864trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3a9c0000c1f01527a3f07e5d48000c1f00007a3ce0d3d48000c1f8494000307fa9c000038392b00000e0fa9e80ed4ee84ba001d3b8a9e80ed4ee01520000e0d38c0000383
noncomputable def c2864trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c247dde1de5091f7787701527dde1dd3d49f7787797527dde1de12800fb95f4c24001d5bca9800fb95f2a7003d24fd38900076d3ea6003ee57e509000756f
noncomputable def c2864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1362712624183) c2864trl c2864trr
noncomputable def c2864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4028276700398) c2864tl c2864tr
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3ec07a1e8f01db479c0038000), (unpackWindows 16 3 5 0x84bbd4f4a9ef5382a7128493094250ea6054c21254ba94f5202a40028000), c2864t⟩
theorem c2864tll_closed : every (GhostNGram.checkLocal c2864M c2864S 2) c2864tll.values = true := by
  decide +kernel
theorem c2864tlr_closed : every (GhostNGram.checkLocal c2864M c2864S 2) c2864tlr.values = true := by
  decide +kernel
theorem c2864tl_closed : every (GhostNGram.checkLocal c2864M c2864S 2) c2864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729742818213) c2864tll c2864tlr (by decide +kernel) c2864tll_closed c2864tlr_closed
theorem c2864trl_closed : every (GhostNGram.checkLocal c2864M c2864S 2) c2864trl.values = true := by
  decide +kernel
theorem c2864trr_closed : every (GhostNGram.checkLocal c2864M c2864S 2) c2864trr.values = true := by
  decide +kernel
theorem c2864tr_closed : every (GhostNGram.checkLocal c2864M c2864S 2) c2864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1362712624183) c2864trl c2864trr (by decide +kernel) c2864trl_closed c2864trr_closed
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 2) c2864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4028276700398) c2864tl c2864tr (by decide +kernel) c2864tl_closed c2864tr_closed
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 8748957357
noncomputable def c2865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d30f80f10fc403d3c30ccc00c03f03030fcc
noncomputable def c2865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0ffccc0f333f8ffef0cfcf3
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2865t⟩
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tl.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tr.values = true := by
  decide +kernel
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 11308957357
noncomputable def c2866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f833d30f8f3e3f300f100c03f033303f1
noncomputable def c2866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcf3f0cff3303cfff3
noncomputable def c2866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2866tl c2866tr
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2866t⟩
theorem c2866tl_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tl.values = true := by
  decide +kernel
theorem c2866tr_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tr.values = true := by
  decide +kernel
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2866tl c2866tr (by decide +kernel) c2866tl_closed c2866tr_closed
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 12588957357
noncomputable def c2867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe0cf4c3e3cf8fcc03c43f000c00f033303f1
noncomputable def c2867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fff3003c0f3f0cff33f3ccc0f
noncomputable def c2867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2867tl c2867tr
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2867t⟩
theorem c2867tl_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tl.values = true := by
  decide +kernel
theorem c2867tr_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tr.values = true := by
  decide +kernel
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2867tl c2867tr (by decide +kernel) c2867tl_closed c2867tr_closed
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 15148957357
noncomputable def c2868tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf3c03f000c3c30fcc3ff0
noncomputable def c2868tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d03c43f1f330fccff3003d
noncomputable def c2868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2868tll c2868tlr
noncomputable def c2868trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccfe3ffbc33fff4c3e33f7cfd3ff4f3e
noncomputable def c2868trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff3cfff3f0fccff
noncomputable def c2868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2868trl c2868trr
noncomputable def c2868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2868tl c2868tr
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2868t⟩
theorem c2868tll_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tll.values = true := by
  decide +kernel
theorem c2868tlr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tlr.values = true := by
  decide +kernel
theorem c2868tl_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2868tll c2868tlr (by decide +kernel) c2868tll_closed c2868tlr_closed
theorem c2868trl_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868trl.values = true := by
  decide +kernel
theorem c2868trr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868trr.values = true := by
  decide +kernel
theorem c2868tr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2868trl c2868trr (by decide +kernel) c2868trl_closed c2868trr_closed
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2868tl c2868tr (by decide +kernel) c2868tl_closed c2868tr_closed
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 16428957357
noncomputable def c2869t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3fcfcff3c0cc303e0cff80cf300cf40ff1fc0f430cc000c003f0003c7f33d
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c2869t⟩
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869t.values = true := by
  decide +kernel
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
