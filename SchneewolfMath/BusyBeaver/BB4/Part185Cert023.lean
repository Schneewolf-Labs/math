import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c2697M : Machine 4 := unpackMachine4 18483367497
noncomputable def c2697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0303c403003f03c2
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2697t⟩
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  decide +kernel
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 18624215497
noncomputable def c2698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f33cfcf30f08ccdf337c3303f0f3cfcf3c3c00c3c300cf00f1
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2698t⟩
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  decide +kernel
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 18624223497
noncomputable def c2699tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2699tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400d0ff3ffc00c4c0d
noncomputable def c2699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2699tll c2699tlr
noncomputable def c2699trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff3303083c2f334fcdff34c33
noncomputable def c2699trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c2699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2699trl c2699trr
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2699t⟩
theorem c2699tll_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tll.values = true := by
  decide +kernel
theorem c2699tlr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tlr.values = true := by
  decide +kernel
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2699tll c2699tlr (by decide +kernel) c2699tll_closed c2699tlr_closed
theorem c2699trl_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699trl.values = true := by
  decide +kernel
theorem c2699trr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699trr.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2699trl c2699trr (by decide +kernel) c2699trl_closed c2699trr_closed
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 18624295497
noncomputable def c2700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff0cfcfd0f08c3f03c4ffcfff00fc00c3c300ff0cfd
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2700t⟩
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  decide +kernel
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 18624303497
noncomputable def c2701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0fc4cfdf3f43fc00c3c3003f00f1
noncomputable def c2701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3ffff43c2f0cfc3f
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2701t⟩
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tl.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tr.values = true := by
  decide +kernel
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 18691367497
noncomputable def c2702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc33f0cccce3f0bfc2f3383c203c70f1c3f0030c0f00fcf0c73c2
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2702t⟩
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  decide +kernel
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 18697767497
noncomputable def c2703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffccef0cf00e3f0bfc233383c2c3c4002f0c403003f30fc03c73c2
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2703t⟩
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  decide +kernel
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 18700967497
noncomputable def c2704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ffc33c0ffcceff08cce30cf3c2c3c43c2f0c403003f30fc03c4fc2
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2704t⟩
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  decide +kernel
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 18713767497
noncomputable def c2705tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6b8c91a00000194c0800072b13027af25bdefa5ebc8005be97af202defa5ebcdef7be90000000ca040036b957c47ad20000a04009175cab000000000600003000379400257d72ac00006b958c9
noncomputable def c2705tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xcf5defacf333d602eb3cccf596facf3019e5d7175ccf58000483019e000163c067df5c5d733d65bdf5980035f5c63e33d602df598067defae2e019e02eb8b806796fae2e000c5d718f8cf5def7d66
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 890534649126) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbeb85d72f7d16fa01757bdcb7b80b7d72a00140018000), (unpackWindows 4 3 5 0x19e67ac0030000), c2705t⟩
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tl.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tr.values = true := by
  decide +kernel
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 890534649126) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 18723367497
noncomputable def c2706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fccfef3fbc33f0c40f100c3c3c03f03c2
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2706t⟩
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  decide +kernel
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 18729767497
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008cf1f3c7c3100c303003f00f1
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffffef0cc3fef0f8cfef3f8ffe
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 18732967497
noncomputable def c2708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfef0ccc3f03c43c200c00fcf0c4cfe
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2708t⟩
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  decide +kernel
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 18739367497
noncomputable def c2709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfff0cccfef3f8c3f03c7ffcf0c43fc00c00fc3ff03c2
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2709t⟩
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  decide +kernel
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 18745767497
noncomputable def c2710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe0f08cfef3fbc3100c00fc0ff00f1
noncomputable def c2710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3ffffbc3330fccff
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2710t⟩
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tl.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tr.values = true := by
  decide +kernel
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 18748967497
noncomputable def c2711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fcc3ff0ffcfff3f83c233fbc3100c00fc03c7c33
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2711t⟩
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  decide +kernel
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 18771367497
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f1003c4f0f1ffcf03f3c3fcf000fcfccf0333c3ccf0f03c000c3c030fc0f00f3c
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f3cfcff3f3fc3cff0333c3cc33f3fcf3833ce3cf38f0ce00f0bf00efc338f033
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 18787367497
noncomputable def c2713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330fcffe0f083fefffbcf103c4cf133f0030c0c00fcf3f3c02
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2713t⟩
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  decide +kernel
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 18803367497
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7ffc03c4cf103f03fc00c30300fc0ffc
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcfffffbc330f083fe3ff8c3f
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 19008215497
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff343c20f34ccdf334fcd0ff3f3c03f033c00c03303cf00f1
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff330ffcf3fccccf33fcfc3f
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 19008223497
noncomputable def c2716tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xd00c433103c40fc00c003c0cf03fc
noncomputable def c2716tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3337ccd0f37f0df03430d3c340cd
noncomputable def c2716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2716tll c2716tlr
noncomputable def c2716trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fccccf3f3cfc3303083c230ccf33
noncomputable def c2716trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f30ffc3f3cfccff
noncomputable def c2716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2716trl c2716trr
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2716t⟩
theorem c2716tll_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tll.values = true := by
  decide +kernel
theorem c2716tlr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tlr.values = true := by
  decide +kernel
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2716tll c2716tlr (by decide +kernel) c2716tll_closed c2716tlr_closed
theorem c2716trl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716trl.values = true := by
  decide +kernel
theorem c2716trr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716trr.values = true := by
  decide +kernel
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2716trl c2716trr (by decide +kernel) c2716trl_closed c2716trr_closed
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 19008239497
noncomputable def c2717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333fccc3c23f37fcdf0ccccdf3343fc00c00fc03c43cd
noncomputable def c2717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cffff3f3ccff330fcf3f
noncomputable def c2717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2717tl c2717tr
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2717t⟩
theorem c2717tl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tl.values = true := by
  decide +kernel
theorem c2717tr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tr.values = true := by
  decide +kernel
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2717tl c2717tr (by decide +kernel) c2717tl_closed c2717tr_closed
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 19008295497
noncomputable def c2718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fc3c2f0cfc3f33f7ffc03c43fc00c00fc3ff3cfd
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2718t⟩
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  decide +kernel
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 19008303497
noncomputable def c2719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff40f100c00fc0ff03f1
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3fffc3f0f0bc3330fccff
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2719t⟩
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tl.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 19008319497
noncomputable def c2720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff0cfcfd0f080f100c00fc33f4c3f
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2720t⟩
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  decide +kernel
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 19091367497
noncomputable def c2721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3bfcef3383c233383ce0ff3f3c03f033c00c03303cf00f1
noncomputable def c2721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffccff3cfff3ff3ffff330ffcf3fccccf33fcfc3f
noncomputable def c2721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2721tl c2721tr
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2721t⟩
theorem c2721tl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tl.values = true := by
  decide +kernel
theorem c2721tr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tr.values = true := by
  decide +kernel
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2721tl c2721tr (by decide +kernel) c2721tl_closed c2721tr_closed
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 19123367497
noncomputable def c2722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffcfef0cfc3f0f0bffc03c43fc00c00fc3ff0cfe
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2722t⟩
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  decide +kernel
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 20480167497
noncomputable def c2723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3c230fc03003f00f1
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2723t⟩
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  decide +kernel
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 21888175497
noncomputable def c2724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcfc2300c3c2c334cc2cf0b0f1c0c40f103f003000f303cc3f00cd
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2724t⟩
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  decide +kernel
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 21952175497
noncomputable def c2725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc3fcf0b0020f08fc203340f1c3c40fc00c003cc3f30cd
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2725t⟩
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  decide +kernel
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 22016175497
noncomputable def c2726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc00cc033f083c2cf0800303340f1c3c40fc00c003cc3f30cd
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2726t⟩
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  decide +kernel
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 21952183497
noncomputable def c2727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f100370fc00c003c03f0031
noncomputable def c2727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcfc2300c3c2c0080c2c30b3c2
noncomputable def c2727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2727tl c2727tr
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2727t⟩
theorem c2727tl_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tl.values = true := by
  decide +kernel
theorem c2727tr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tr.values = true := by
  decide +kernel
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2727tl c2727tr (by decide +kernel) c2727tl_closed c2727tr_closed
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 22016183497
noncomputable def c2728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f100370fc00c003c03f0031
noncomputable def c2728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f000f003300f3c2030b0c20f08fc2
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2728t⟩
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tl.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tr.values = true := by
  decide +kernel
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 21763391497
noncomputable def c2729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0800e03c403003f00cd
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2729t⟩
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  decide +kernel
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 21769791497
noncomputable def c2730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c200380cd00c00fc03c4002
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2730t⟩
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  decide +kernel
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 21779391497
noncomputable def c2731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0800e03c403003f00cd
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2731t⟩
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  decide +kernel
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 21785791497
noncomputable def c2732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c200380cd00c00fc03c4002
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2732t⟩
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  decide +kernel
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 21795391497
noncomputable def c2733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c200f80f100c0c3003f00cd
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2733t⟩
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  decide +kernel
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 21798591497
noncomputable def c2734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3370f13034c3100c00fcc3f00f1
noncomputable def c2734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3f8fc2c0083c2cf0803e
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2734t⟩
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tl.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734tr.values = true := by
  decide +kernel
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 21801791497
noncomputable def c2735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c02f3c40cd30080f100c303003f0cf1
noncomputable def c2735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbcfe00fbc3e33f83fe
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2735t⟩
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tl.values = true := by
  decide +kernel
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735tr.values = true := by
  decide +kernel
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 21811391497
noncomputable def c2736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0fe0f0803e0ff80cd03c43f103f003003c03f00ff03cd
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2736t⟩
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  decide +kernel
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 21814591497
noncomputable def c2737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0803e03c403003f00cd
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2737t⟩
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  decide +kernel
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 21760199497
noncomputable def c2738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0803f03c403003f00cd
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2738t⟩
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  decide +kernel
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 21760215497
noncomputable def c2739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc3c230fc0f100c033003f00cd
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2739t⟩
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  decide +kernel
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 22464223497
noncomputable def c2740tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcf3f3c3c0cf3f3cf3c3ff000c3c30fcc003c
noncomputable def c2740tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0d0337c0d0c34f0d03c400dfff00310cc4c0d
noncomputable def c2740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2740tll c2740tlr
noncomputable def c2740trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33ff340c2f3343cd3f343c2
noncomputable def c2740trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0fcf3f3fcfff330fff3f
noncomputable def c2740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2740trl c2740trr
noncomputable def c2740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2740tl c2740tr
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2740t⟩
theorem c2740tll_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tll.values = true := by
  decide +kernel
theorem c2740tlr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tlr.values = true := by
  decide +kernel
theorem c2740tl_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2740tll c2740tlr (by decide +kernel) c2740tll_closed c2740tlr_closed
theorem c2740trl_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740trl.values = true := by
  decide +kernel
theorem c2740trr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740trr.values = true := by
  decide +kernel
theorem c2740tr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2740trl c2740trr (by decide +kernel) c2740trl_closed c2740trr_closed
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2740tl c2740tr (by decide +kernel) c2740tl_closed c2740tr_closed
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 22656223497
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc340cd0c34c0df034f0d03c40310cc433c00c003c03f000d
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f33cfcf3f0ffc333ccc3c2f3340c230cff33
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 21760231497
noncomputable def c2742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f083cd0c08c3f0fc43fc03c43f000c00f003f00cd
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2742t⟩
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  decide +kernel
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 21824239497
noncomputable def c2743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0c0c3cd0f08c3f0fc43fc03c43f000c00f003f00cd
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2743t⟩
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  decide +kernel
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 21888239497
noncomputable def c2744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0830303c403003f00cd
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2744t⟩
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  decide +kernel
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 21952239497
noncomputable def c2745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40cdc3370fc00c003c03f00f1
noncomputable def c2745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c0f3033c0cfc2c3083c2cf08c03
noncomputable def c2745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2745tl c2745tr
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2745t⟩
theorem c2745tl_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tl.values = true := by
  decide +kernel
theorem c2745tr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tr.values = true := by
  decide +kernel
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2745tl c2745tr (by decide +kernel) c2745tl_closed c2745tr_closed
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 22016239497
noncomputable def c2746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0c0c0c300fc0cd00c00fc03c43c2
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2746t⟩
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  decide +kernel
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 22272239497
noncomputable def c2747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3c20c0cc3f03c40cd00c033003f0002
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2747t⟩
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  decide +kernel
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 22464239497
noncomputable def c2748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3330f343c230fc3fc03c4ff000c0cf003f00cd
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2748t⟩
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  decide +kernel
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 22656239497
noncomputable def c2749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f33ccc3f0cfcccd0f080f100c00fc0334333
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2749t⟩
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  decide +kernel
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 21952255497
noncomputable def c2750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fff0bc03cf0b0020f08fc203f40f1c3c40fc00c0c3cc3f30fd
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2750t⟩
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  decide +kernel
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 22016255497
noncomputable def c2751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff003f00ffc2cf08fc2000f0fdc3c40fdc3f003030f00fc03c43c2
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2751t⟩
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  decide +kernel
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 22336255497
noncomputable def c2752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c2f00c0f100c0c3c03f00fd
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2752t⟩
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  decide +kernel
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 22976255497
noncomputable def c2753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf3f00f103f40fc00c0c3cf0f0cfc
noncomputable def c2753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fc3c20ff4ffdfff7c33
noncomputable def c2753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2753tl c2753tr
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2753t⟩
theorem c2753tl_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tl.values = true := by
  decide +kernel
theorem c2753tr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tr.values = true := by
  decide +kernel
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2753tl c2753tr (by decide +kernel) c2753tl_closed c2753tr_closed
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 21766663497
noncomputable def c2754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4c3100c00fcc3f3c31
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f033b0ce333b3c203f70fd0f08fc2
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2754t⟩
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 21769863497
noncomputable def c2755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff00e333b3c200083c23f080fdc3c4c3df0c403003f30fc03c70fd
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2755t⟩
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  decide +kernel
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 21773063497
noncomputable def c2756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f7c3dffc4c3d03f43f133c7cf1f0c403003f03fc03c4ff1
noncomputable def c2756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fff3ffc3fcc3f03fccffff383ce3f38ccefff43c2f33b03f
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2756t⟩
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tl.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tr.values = true := by
  decide +kernel
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 21785863497
noncomputable def c2757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c43fc00c033003f3c31
noncomputable def c2757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f7f3d30f7c3d3cf40fd
noncomputable def c2757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2757tll c2757tlr
noncomputable def c2757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3800efff40020f08c0e
noncomputable def c2757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fffce333bcce3f38c3f
noncomputable def c2757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2757trl c2757trr
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2757t⟩
theorem c2757tll_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tll.values = true := by
  decide +kernel
theorem c2757tlr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tlr.values = true := by
  decide +kernel
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2757tll c2757tlr (by decide +kernel) c2757tll_closed c2757tlr_closed
theorem c2757trl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757trl.values = true := by
  decide +kernel
theorem c2757trr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757trr.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2757trl c2757trr (by decide +kernel) c2757trl_closed c2757trr_closed
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 21789063497
noncomputable def c2758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd3cf4c3df0f7f3df3c7f3103c43fc00c00fcf0c7ff1
noncomputable def c2758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3cfcc3f0cfff3f3f38ccef33bffd0ff4ffd0f0bfce
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2758t⟩
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tl.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tr.values = true := by
  decide +kernel
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 21798663497
noncomputable def c2759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe30fc0fd0f08cfe03c4c3d00c00fcf0c7c3d
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2759t⟩
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  decide +kernel
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 21801863497
noncomputable def c2760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd33c7cf130f7c3100c303003f00f1
noncomputable def c2760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbcfe0f0bc3e33f83fe
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2760t⟩
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tl.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tr.values = true := by
  decide +kernel
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 21805063497
noncomputable def c2761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33fbcfd0f0bcfe03f4c3df0f7c3100c00fc03c4cfd
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2761t⟩
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  decide +kernel
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 21811463497
noncomputable def c2762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f7c3d3ff3ffc00c00fc0ff3c31
noncomputable def c2762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcfe30fccfffff43c2f3f43fd3ff4cfe
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2762t⟩
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tl.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tr.values = true := by
  decide +kernel
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 21814663497
noncomputable def c2763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fccfef3fbffd0ff4ffd0f08cfdf0f40fd03c403003f3c3130f7cfd
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2763t⟩
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  decide +kernel
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 21817863497
noncomputable def c2764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7c3d03f4cfdf0c40f100c00fc0ff0c3d
noncomputable def c2764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffffe30fccfff3f83fefff43c233f8ffe
noncomputable def c2764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2764tl c2764tr
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2764t⟩
theorem c2764tl_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tl.values = true := by
  decide +kernel
theorem c2764tr_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tr.values = true := by
  decide +kernel
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2764tl c2764tr (by decide +kernel) c2764tl_closed c2764tr_closed
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 21821063497
noncomputable def c2765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4c3df0f40fdf0c40f100c00fc0ff03f1
noncomputable def c2765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccff0ffcfff33fbcfe3ff7ffd0f08c3f
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2765t⟩
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tl.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tr.values = true := by
  decide +kernel
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 21763471497
noncomputable def c2766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3c230383ce03c4cf100c303003f00fd
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2766t⟩
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  decide +kernel
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 21769871497
noncomputable def c2767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e30ff3c2c0083c23f0b0f103f70fc00c00fc03c70fd
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2767t⟩
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  decide +kernel
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 21785871497
noncomputable def c2768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f0800e30380fd00c00fc03c4002
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2768t⟩
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  decide +kernel
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 21789071497
noncomputable def c2769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0e00fc0fd00c00fc03c43c2
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2769t⟩
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  decide +kernel
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 21795471497
noncomputable def c2770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e30ffcfd0f08c3e03c40fd00c3c3003f0cfd
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2770t⟩
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  decide +kernel
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 21798671497
noncomputable def c2771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7cf1f0f40fdf0c40f100c303003f0cf1
noncomputable def c2771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3fe3ffbffef0f8cfef0083c230fbcfe
noncomputable def c2771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2771tl c2771tr
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2771t⟩
theorem c2771tl_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tl.values = true := by
  decide +kernel
theorem c2771tr_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771tr.values = true := by
  decide +kernel
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2771tl c2771tr (by decide +kernel) c2771tl_closed c2771tr_closed
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 21801871497
noncomputable def c2772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00bcf103f40f100c303003f0cf1
noncomputable def c2772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbcfe30fbc3e33f83fe
noncomputable def c2772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2772tl c2772tr
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2772t⟩
theorem c2772tl_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772tl.values = true := by
  decide +kernel
theorem c2772tr_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772tr.values = true := by
  decide +kernel
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2772tl c2772tr (by decide +kernel) c2772tl_closed c2772tr_closed
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 21811471497
noncomputable def c2773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2773t⟩
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  decide +kernel
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 21814671497
noncomputable def c2774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2774t⟩
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  decide +kernel
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 21817871497
noncomputable def c2775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3e03f80fd00c00fc03c43c2
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2775t⟩
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  decide +kernel
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 21821071497
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcc3f33f8ffe03fc3c203f43fd03c403003f03fc0fc4c3e
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 21760279497
noncomputable def c2777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf08c3f03c403003f00fd
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2777t⟩
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  decide +kernel
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 21760295497
noncomputable def c2778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff43c230fc0f10fc40fc00c03f00ff00fd
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2778t⟩
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  decide +kernel
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 21760303497
noncomputable def c2779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3fd0f08c3f03c43f100c00fc0ff00fd
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2779t⟩
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  decide +kernel
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 21760311497
noncomputable def c2780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf08c3f03c403003f00fd
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2780t⟩
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  decide +kernel
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 21824319497
noncomputable def c2781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f083c303c403003f00fd
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2781t⟩
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  decide +kernel
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 21888319497
noncomputable def c2782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f083c303c403003f00fd
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2782t⟩
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  decide +kernel
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 22016319497
noncomputable def c2783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3c330fccff0ff43f103f43fc00c00fc03c43c2
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2783t⟩
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  decide +kernel
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 22272319497
noncomputable def c2784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccff0f083fd0c083c30fc43fc03c43f000c00f003f00fd
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2784t⟩
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  decide +kernel
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 22464319497
noncomputable def c2785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f103f4cfd0ff0ffc00c00fc33f00f1
noncomputable def c2785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0f083f330fccff
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2785t⟩
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tl.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tr.values = true := by
  decide +kernel
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 22528319497
noncomputable def c2786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff0fccffd0f08c3f33f43f103f43fc00c00fc03c43fd
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2786t⟩
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  decide +kernel
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 22656319497
noncomputable def c2787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3c20fccc3f03c40fd00c00fc0ff03fd
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2787t⟩
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  decide +kernel
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 22912319497
noncomputable def c2788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc3c20fccc3f03c40fd00c00fc0ff03fd
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2788t⟩
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  decide +kernel
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 23171367497
noncomputable def c2789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0ce300cfc20f0b3c2033b0f1c0c40f103f003000f303cc3f0cc2
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2789t⟩
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  decide +kernel
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 23811367497
noncomputable def c2790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fccce30cc0cecf08fc2c33b0f1f0c40f103f003000f303cc3f03c2
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2790t⟩
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  decide +kernel
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 23046575497
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080ce03c403003f000d
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 23046591497
noncomputable def c2792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c2033800d00c00fc03c4002
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2792t⟩
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  decide +kernel
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 23046615497
noncomputable def c2793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080ce03c403003f000d
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2793t⟩
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  decide +kernel
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 23046631497
noncomputable def c2794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c2033800d00c00fc03c4002
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2794t⟩
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  decide +kernel
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 23046663497
noncomputable def c2795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c203380f100c00fc30c403d
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2795t⟩
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  decide +kernel
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 23046695497
noncomputable def c2796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0ce0ff43c20f3803d03c43f103f003003c03f00ff00fd
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2796t⟩
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  decide +kernel
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 23046703497
noncomputable def c2797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080ce03c403003f003d
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2797t⟩
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  decide +kernel
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 23049767497
noncomputable def c2798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00e033800200c00fc03c43c2
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2798t⟩
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  decide +kernel
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 23180967497
noncomputable def c2799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2c0c40f1c3c40fc00c003cc0f30fc
noncomputable def c2799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc338c0300fcfc233083c2cf080ce
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2799t⟩
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tl.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799tr.values = true := by
  decide +kernel
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 23820967497
noncomputable def c2800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3080f1c3c40c203f30fc00c003cc0f3c31
noncomputable def c2800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc3300ff03f033b0ce0f0b3c23f08cce
noncomputable def c2800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2800tl c2800tr
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2800t⟩
theorem c2800tl_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tl.values = true := by
  decide +kernel
theorem c2800tr_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tr.values = true := by
  decide +kernel
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2800tl c2800tr (by decide +kernel) c2800tl_closed c2800tr_closed
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 23059367497
noncomputable def c2801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0ce30fc0f100c033003f03c2
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2801t⟩
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  decide +kernel
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 23126567497
noncomputable def c2802tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30f000c3030ccc33f0
noncomputable def c2802tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc40f1c3c4331c3f03fccff3331
noncomputable def c2802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2802tll c2802tlr
noncomputable def c2802trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3f080cec3383c2030b0c2330b3c2
noncomputable def c2802trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcf3f33fcfc3300cf03330cc3f
noncomputable def c2802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2802trl c2802trr
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2802t⟩
theorem c2802tll_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tll.values = true := by
  decide +kernel
theorem c2802tlr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tlr.values = true := by
  decide +kernel
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2802tll c2802tlr (by decide +kernel) c2802tll_closed c2802tlr_closed
theorem c2802trl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trl.values = true := by
  decide +kernel
theorem c2802trr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802trr.values = true := by
  decide +kernel
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2802trl c2802trr (by decide +kernel) c2802trl_closed c2802trr_closed
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 23254567497
noncomputable def c2803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f033cccf00fc0fc003c00c033003c303c
noncomputable def c2803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0f10fc73f1ccc4f31cff0c310cc40f1
noncomputable def c2803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c2803tll c2803tlr
noncomputable def c2803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33b00ecc380ce0f0b3c2030b0c23308fc2
noncomputable def c2803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fccc3cf38c033c0cfc3
noncomputable def c2803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2803trl c2803trr
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2803t⟩
theorem c2803tll_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tll.values = true := by
  decide +kernel
theorem c2803tlr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tlr.values = true := by
  decide +kernel
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c2803tll c2803tlr (by decide +kernel) c2803tll_closed c2803tlr_closed
theorem c2803trl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803trl.values = true := by
  decide +kernel
theorem c2803trr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803trr.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2803trl c2803trr (by decide +kernel) c2803trl_closed c2803trr_closed
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 23318567497
noncomputable def c2804tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc40fcc3f033c00c003cc0f333c
noncomputable def c2804tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf08cc20f080c23cc40f1c3c70c2
noncomputable def c2804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c2804tll c2804tlr
noncomputable def c2804trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0f003033b0ce000cc03
noncomputable def c2804trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccff03fc30ccc300fcc3f
noncomputable def c2804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2804trl c2804trr
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2804t⟩
theorem c2804tll_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tll.values = true := by
  decide +kernel
theorem c2804tlr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tlr.values = true := by
  decide +kernel
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c2804tll c2804tlr (by decide +kernel) c2804tll_closed c2804tlr_closed
theorem c2804trl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804trl.values = true := by
  decide +kernel
theorem c2804trr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804trr.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2804trl c2804trr (by decide +kernel) c2804trl_closed c2804trr_closed
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 23065767497
noncomputable def c2805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0f383c20338c3f0fc43fc03c43f000c00f003f0302
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2805t⟩
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  decide +kernel
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 23196967497
noncomputable def c2806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f033830303c403003f03c2
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2806t⟩
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  decide +kernel
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 23836967497
noncomputable def c2807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc33303383ce30fccf13fc43fc00c00fc03c43c2
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2807t⟩
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  decide +kernel
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 24156967497
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33330fc3c200c00fc03c40ce
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 23203367497
noncomputable def c2809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2c0c40f1c3c40fc00c303c30f30fc
noncomputable def c2809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f8c03f00ffc20f0b3c23f080fe
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2809t⟩
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tl.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tr.values = true := by
  decide +kernel
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 23267367497
noncomputable def c2810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3fbc03ff0b3c23f080fec0080f1c3c40fc00c0c3cc3f03c2
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2810t⟩
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  decide +kernel
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 23843367497
noncomputable def c2811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc3f03f8cfef3fbc3103c7c3c00c0c3c03f03c2
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2811t⟩
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  decide +kernel
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 23907367497
noncomputable def c2812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7cfc03c4cf1f0f00fc00c303030f0cfc
noncomputable def c2812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffffef0ccc3ff3f83fe0f080fe33f8ffe
noncomputable def c2812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2812tl c2812tr
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2812t⟩
theorem c2812tl_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tl.values = true := by
  decide +kernel
theorem c2812tr_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tr.values = true := by
  decide +kernel
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2812tl c2812tr (by decide +kernel) c2812tl_closed c2812tr_closed
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 23078591497
noncomputable def c2813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fe30fcfc20f0b3c203fb0f130370fc00c00fc03c7002
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2813t⟩
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  decide +kernel
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 23078631497
noncomputable def c2814t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0f0803e03f80f100c00fc30c4c0d
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2814t⟩
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  decide +kernel
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 23078663497
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe30fc3c203f8cfe03c4c3d00c00fcf0c7c3d
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 23078671497
noncomputable def c2816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7cf130f7c3df0c40f100c303003f0cf1
noncomputable def c2816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3fe3ffbffe03f8cfef0083c2f0fbcfe
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2816t⟩
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tl.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816tr.values = true := by
  decide +kernel
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 23078695497
noncomputable def c2817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c403003f0c3d
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2817t⟩
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  decide +kernel
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 23078703497
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc0fe3ff43c20ff8cfd30f40fd03c403003f03fc0fc43fd
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 23078711497
noncomputable def c2819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f080fe03c403003f0c3d
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2819t⟩
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  decide +kernel
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 23078719497
noncomputable def c2820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe30fcc3d00c00fc03c43c2
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2820t⟩
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  decide +kernel
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 23081767497
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0bcf1f0080f100c303003f0cf1
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcffefffbcfef0f80fe33f83fe
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 23084967497
noncomputable def c2822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3f03c403003f03c2
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2822t⟩
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  decide +kernel
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 23091367497
noncomputable def c2823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff03f83fe30fc0f10fc40fc00c03f00ff03c2
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2823t⟩
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  decide +kernel
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 23094567497
noncomputable def c2824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0fe0ff8c3f03c43f100c00fc0ff03c2
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2824t⟩
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  decide +kernel
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 23097767497
noncomputable def c2825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3f8c3f03c403003f03c2
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2825t⟩
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  decide +kernel
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 23804967497
noncomputable def c2826tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe03c43c203f83fc00c00fc33f0ffc
noncomputable def c2826tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ff83f330fccff
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2826t⟩
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tl.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826tr.values = true := by
  decide +kernel
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 24188967497
noncomputable def c2827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff83f330fc3f10f083fc00c00fc03c40fe
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2827t⟩
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  decide +kernel
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 24384167497
noncomputable def c2828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0cc3f03c403003f03c2
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2828t⟩
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  decide +kernel
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 24448175497
noncomputable def c2829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd03f30fc00c003cc0f3031
noncomputable def c2829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfc330fc0ff300c3c30f0b3c23f0b3c3
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2829t⟩
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tl.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tr.values = true := by
  decide +kernel
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 24448215497
noncomputable def c2830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f03c40cd00c033003f03c2
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2830t⟩
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  decide +kernel
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 24448231497
noncomputable def c2831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3340f10fc40fc00c00f00fc03fc
noncomputable def c2831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f0c083c20f0c0ff
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2831t⟩
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  decide +kernel
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 24448295497
noncomputable def c2832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3c20f0c0ff03f40f10fc40fc00c03f00ff03fd
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2832t⟩
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  decide +kernel
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 24448303497
noncomputable def c2833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3c330fccff0ff43f103f43fc00c00fc03c43c2
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2833t⟩
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  decide +kernel
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 24531367497
noncomputable def c2834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f03c43c200c033003f00ce
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2834t⟩
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  decide +kernel
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 24534567497
noncomputable def c2835tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fcccf00fcc3f003cc0f00f000c03300fc033c
noncomputable def c2835tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b3f1c00b30203c70f10cc73313cc43f1
noncomputable def c2835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2835tll c2835tlr
noncomputable def c2835trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc033c0f0ce0f3b3cec03b30e0f0b3c23f080ce
noncomputable def c2835trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff30fcf3f0f0f3c33f0c0ff
noncomputable def c2835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c2835trl c2835trr
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2835t⟩
theorem c2835tll_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tll.values = true := by
  decide +kernel
theorem c2835tlr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tlr.values = true := by
  decide +kernel
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2835tll c2835tlr (by decide +kernel) c2835tll_closed c2835tlr_closed
theorem c2835trl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835trl.values = true := by
  decide +kernel
theorem c2835trr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835trr.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c2835trl c2835trr (by decide +kernel) c2835trl_closed c2835trr_closed
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 24547367497
noncomputable def c2836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0b0020f0b3c2c3f00f100c0c3c03f30f1
noncomputable def c2836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fffc330fc0ff0f0f3c303fb0fef00cfc3
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2836t⟩
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tl.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tr.values = true := by
  decide +kernel
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 24563367497
noncomputable def c2837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3fe0f0c0ff0f080f10fc40fc00c03f00ff00fe
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2837t⟩
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  decide +kernel
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 24566567497
noncomputable def c2838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff03fc3c330fccff03f83f10f083fc00c00fc03c43fe
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2838t⟩
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  decide +kernel
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 24768255497
noncomputable def c2839tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0f3c30f3ff000f3c3cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c2839tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33d3cf4c3d03c403df0f4ffcfff3cfc03f0cfc0ff0331
noncomputable def c2839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2839tll c2839tlr
noncomputable def c2839trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03330fc030f08c033c0cffdfff7cfd03f4cfd0ff40c2
noncomputable def c2839trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc3f3cfffc30f0cfc330fff3f
noncomputable def c2839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2839trl c2839trr
noncomputable def c2839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2839tl c2839tr
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2839t⟩
theorem c2839tll_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tll.values = true := by
  decide +kernel
theorem c2839tlr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tlr.values = true := by
  decide +kernel
theorem c2839tl_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2839tll c2839tlr (by decide +kernel) c2839tll_closed c2839tlr_closed
theorem c2839trl_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839trl.values = true := by
  decide +kernel
theorem c2839trr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839trr.values = true := by
  decide +kernel
theorem c2839tr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2839trl c2839trr (by decide +kernel) c2839trl_closed c2839trr_closed
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2839tl c2839tr (by decide +kernel) c2839tl_closed c2839tr_closed
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 24768271497
noncomputable def c2840t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303ff303f003fc33c30cf0803c30c0fc0cc2003c40f3d303f0003003cf000fc03cc403c2
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c2840t⟩
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 2) c2840t.values = true := by
  decide +kernel
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 24832167497
noncomputable def c2841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3c20f0c0ff0fc43fc03c43f000c00f003f0302
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2841t⟩
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  decide +kernel
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 25024167497
noncomputable def c2842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f303c43c20ff003003f0cfc3ff0c3f
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2842t⟩
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  decide +kernel
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 25088239497
noncomputable def c2843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff30fc3f300fc33f0f08f0d33340f100c00fc30340f3
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2843t⟩
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  decide +kernel
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 25088279497
noncomputable def c2844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f33ff43c203c403003f03fc33f4c3f
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2844t⟩
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  decide +kernel
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 25088295497
noncomputable def c2845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fccfd3ff43fc00c00fc03c43c2
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2845t⟩
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  decide +kernel
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 25088303497
noncomputable def c2846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff33fc3ff30fc3c20fcc0ff0ff43f133f43fc00c00fc03c4ffd
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2846t⟩
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  decide +kernel
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 25088319497
noncomputable def c2847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fccfd3ff43fc00c00fc03c43c2
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2847t⟩
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  decide +kernel
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 25171367497
noncomputable def c2848tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33c00cf0333c3ccf0f03c000c3c0300c0f3f03c
noncomputable def c2848tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c23c3c7f0f1fc00800fc0fcf0ff3cffcf000f1
noncomputable def c2848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c2848tll c2848tlr
noncomputable def c2848trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0333cf3bf3ce3c0cff0cefc03830ce3c33833ce
noncomputable def c2848trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff3f30c0fc33f33c3cff0f300fccf3f3
noncomputable def c2848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c2848trl c2848trr
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2848t⟩
theorem c2848tll_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tll.values = true := by
  decide +kernel
theorem c2848tlr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tlr.values = true := by
  decide +kernel
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c2848tll c2848tlr (by decide +kernel) c2848tll_closed c2848tlr_closed
theorem c2848trl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848trl.values = true := by
  decide +kernel
theorem c2848trr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848trr.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c2848trl c2848trr (by decide +kernel) c2848trl_closed c2848trr_closed
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 25187367497
noncomputable def c2849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0083c233c7ffc03c7cf10ff0cfcf3f3c3c00c303003f0ffc
noncomputable def c2849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f330ffffe0ff8ffef0cfc3f
noncomputable def c2849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2849tl c2849tr
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2849t⟩
theorem c2849tl_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tl.values = true := by
  decide +kernel
theorem c2849tr_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849tr.values = true := by
  decide +kernel
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2849tl c2849tr (by decide +kernel) c2849tl_closed c2849tr_closed
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 25203367497
noncomputable def c2850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fccc3f33fc3c233f83fc00c00fc03c4ffe
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2850t⟩
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  decide +kernel
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 25408167497
noncomputable def c2851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fc0ff33fc3f10f083fc00c00fc03c43f3
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2851t⟩
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  decide +kernel
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 25472167497
noncomputable def c2852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcc3f03fccff03c43c200c00fc0ff03f3
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2852t⟩
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  decide +kernel
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 140991597
noncomputable def c2853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c300380c20f0800303340f100340fc00c003c00c4002
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2853t⟩
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853t.values = true := by
  decide +kernel
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 163391597
noncomputable def c2854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3c200f80f100c0c3003f00cd
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2854t⟩
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854t.values = true := by
  decide +kernel
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 172991597
noncomputable def c2855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3370f1c0340cdc3f303100c303c03f00f1
noncomputable def c2855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c33f0803e33083c2cf08c03
noncomputable def c2855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2855tl c2855tr
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2855t⟩
theorem c2855tl_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tl.values = true := by
  decide +kernel
theorem c2855tr_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855tr.values = true := by
  decide +kernel
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2855tl c2855tr (by decide +kernel) c2855tl_closed c2855tr_closed
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 3968199597
noncomputable def c2856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c20f0c0cd00c00fc03c4002
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2856t⟩
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  decide +kernel
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 147463597
noncomputable def c2857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc433f13cfc43cf13c3c40cf13f3c400f1033f0f03103cf0003003cc0033c003f030f1
noncomputable def c2857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c30ff380cc30cf3830ce00f380fce033f43f3d003f4333d0c0f4033d03cf403c2
noncomputable def c2857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2857tl c2857tr
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2857t⟩
theorem c2857tl_closed : every (GhostNGram.checkLocal c2857M c2857S 2) c2857tl.values = true := by
  decide +kernel
theorem c2857tr_closed : every (GhostNGram.checkLocal c2857M c2857S 2) c2857tr.values = true := by
  decide +kernel
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 2) c2857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2857tl c2857tr (by decide +kernel) c2857tl_closed c2857tr_closed
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 147471597
noncomputable def c2858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf33f000f303cccc0f3000c30300cc30f0
noncomputable def c2858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4ff100f703d03c70f1c3f03fccff0cf1
noncomputable def c2858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2858tll c2858tlr
noncomputable def c2858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc23038cc20f0b3c2cff4c0203f70fd0ff4f02
noncomputable def c2858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c33f380c333383cecf3b0c3
noncomputable def c2858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2858trl c2858trr
noncomputable def c2858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2858tl c2858tr
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2858t⟩
theorem c2858tll_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tll.values = true := by
  decide +kernel
theorem c2858tlr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tlr.values = true := by
  decide +kernel
theorem c2858tl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2858tll c2858tlr (by decide +kernel) c2858tll_closed c2858tlr_closed
theorem c2858trl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858trl.values = true := by
  decide +kernel
theorem c2858trr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858trr.values = true := by
  decide +kernel
theorem c2858tr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2858trl c2858trr (by decide +kernel) c2858trl_closed c2858trr_closed
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2858tl c2858tr (by decide +kernel) c2858tl_closed c2858tr_closed
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 163471597
noncomputable def c2859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0f0fcfd0f08c3e03c40fd00c3c3003f0cfd
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2859t⟩
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  decide +kernel
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 179471597
noncomputable def c2860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c30f08c3e03c403003f00fd
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2860t⟩
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  decide +kernel
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 3968279597
noncomputable def c2861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fcf0cfc33f083c2cf083c3c3f70f103f70fc00c00fc03c7002
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2861t⟩
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  decide +kernel
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 7808279597
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c403dc0f70fcc0c703c00c003c03f00f1
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3303ccc30f0f3c3300c0c30f0b3c23f0b0c3
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 20608279597
noncomputable def c2863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f083c303c403003f00fd
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2863t⟩
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  decide +kernel
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 198599597
noncomputable def c2864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30f080ce000c00d00c00fc03c4002
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2864t⟩
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  decide +kernel
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 198679597
noncomputable def c2865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f0ce3f080ce300c3c200f700203c403003f30fcc3c73c2
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2865t⟩
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  decide +kernel
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 2764967597
noncomputable def c2866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c00f000c00e03380c303080f100080fc00c003c00c43c2
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2866t⟩
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  decide +kernel
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 15564967597
noncomputable def c2867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce0f0c0f100c00fc30c43c2
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2867t⟩
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  decide +kernel
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 5347367597
noncomputable def c2868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0fe000c3c303c400200c0c3c03f03c2
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2868t⟩
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  decide +kernel
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 7907367597
noncomputable def c2869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c203f83c33cf00fc00c033030f00f1
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c2869t⟩
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  decide +kernel
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 10467367597
noncomputable def c2870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff0cfc0ff0c3c00c00f00fc00fc
noncomputable def c2870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c3033c0fe0fc43020f083fe
noncomputable def c2870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2870tl c2870tr
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2870t⟩
theorem c2870tl_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tl.values = true := by
  decide +kernel
theorem c2870tr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tr.values = true := by
  decide +kernel
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2870tl c2870tr (by decide +kernel) c2870tl_closed c2870tr_closed
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 14307367597
noncomputable def c2871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0f100c0c3c03f03c2
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2871t⟩
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  decide +kernel
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 18147367597
noncomputable def c2872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0b0020f0b3c2c3f00f100c0c3c03f30f1
noncomputable def c2872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fffc330fc0ff0f0f3c303fb0fef00cfc3
noncomputable def c2872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2872tl c2872tr
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2872t⟩
theorem c2872tl_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tl.values = true := by
  decide +kernel
theorem c2872tr_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tr.values = true := by
  decide +kernel
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2872tl c2872tr (by decide +kernel) c2872tl_closed c2872tr_closed
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 20707367597
noncomputable def c2873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f0c0ff03f83f10f083fe3ff0cfc0ff0c3c00c03f003f00f1
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2873t⟩
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  decide +kernel
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 21987367597
noncomputable def c2874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0ff83c203f83c303c43fc3ff00fc00c0c3c33f03f1
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2874t⟩
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  decide +kernel
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 23267367597
noncomputable def c2875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0f100c0c3c03f03c2
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2875t⟩
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  decide +kernel
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 24547367597
noncomputable def c2876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0fe0f0c0f100c0c3c03f03c2
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2876t⟩
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  decide +kernel
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 230599597
noncomputable def c2877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0f0fe3f080fec00c3c2303400203c403003f30fcc3c73c2
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2877t⟩
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  decide +kernel
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 230679597
noncomputable def c2878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c230f70020f080f100c00fcc3f30f1
noncomputable def c2878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0fc03ff080fec3f83c3
noncomputable def c2878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2878tl c2878tr
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2878t⟩
theorem c2878tl_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tl.values = true := by
  decide +kernel
theorem c2878tr_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878tr.values = true := by
  decide +kernel
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2878tl c2878tr (by decide +kernel) c2878tl_closed c2878tr_closed
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 2796967597
noncomputable def c2879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0f1c008cc2c3f303100c303c03f00f1
noncomputable def c2879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c3cf0cfc3c3f8c033f0b03e03f8cc3
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2879t⟩
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tl.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tr.values = true := by
  decide +kernel
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 7916967597
noncomputable def c2880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f0b0f1c0083c203f30fc00c003cc0f00f1
noncomputable def c2880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3303ccc30f0f3c3300c0c3c0f80fec3fb0c3
noncomputable def c2880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2880tl c2880tr
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2880t⟩
theorem c2880tl_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880tl.values = true := by
  decide +kernel
theorem c2880tr_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880tr.values = true := by
  decide +kernel
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2880tl c2880tr (by decide +kernel) c2880tl_closed c2880tr_closed
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 15596967597
noncomputable def c2881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fccfef3f83c303c43c200c00fcf0c40fe
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2881t⟩
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  decide +kernel
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 20716967597
noncomputable def c2882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f03f83c303c403003f03c2
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2882t⟩
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  decide +kernel
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 2816191597
noncomputable def c2883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c3c20f0c00d00c00fc03c4002
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2883t⟩
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  decide +kernel
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 4102567597
noncomputable def c2884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0c30f0800e0f0c0f100080fc00c003c00c40c2
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2884t⟩
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  decide +kernel
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 14336167597
noncomputable def c2885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f083c303f003030f00f1
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2885t⟩
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  decide +kernel
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 15616191597
noncomputable def c2886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3f0c0ff0f0f3c23f0b3c3c00b0f130370fc00c00fc03c43c2
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2886t⟩
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  decide +kernel
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 15616199597
noncomputable def c2887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcfc303fc3c3000f003cf0f3c230343c203c403003f30fcc3c4fc2
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2887t⟩
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  decide +kernel
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 15616255597
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff0f0fcfd0f080fff0f40f130f7c3c00c3c3003f0cfd
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 15616279597
noncomputable def c2889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc230f43c2cf080f100c00fcc3f30f1
noncomputable def c2889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c3000f003f00f3c3
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2889t⟩
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tl.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tr.values = true := by
  decide +kernel
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 15616295597
noncomputable def c2890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f083c303c403003f0c3d
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2890t⟩
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  decide +kernel
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 15616303597
noncomputable def c2891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff0f083fd3ff43c303f43f130f43fc00c00fc03c4cfd
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2891t⟩
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  decide +kernel
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 15616319597
noncomputable def c2892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f083c303c403003f0c3d
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2892t⟩
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  decide +kernel
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 16915367597
noncomputable def c2893tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf10c3c40cf1033f00c3c003f000f133fc0cf3030fc0cc30000c0c03003cc0003c
noncomputable def c2893tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff030fc00ff00f0c0fce0030c003f0fc38300e0f0383f020c0083c0200f0803ce
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c2893t⟩
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893tl.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893tr.values = true := by
  decide +kernel
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 2) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 16947367597
noncomputable def c2894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f83c303c403003f03c2
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2894t⟩
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  decide +kernel
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 4556967597
noncomputable def c2895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0ce0fcc00f03c400200c00fc33f03c2
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2895t⟩
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  decide +kernel
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 4588967597
noncomputable def c2896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0b0f1c0083c233f3cfc00c00fcc3f00f1
noncomputable def c2896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303c3cfcf3f3f303fb0fe0fccff3
noncomputable def c2896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c2896tl c2896tr
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2896t⟩
theorem c2896tl_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tl.values = true := by
  decide +kernel
theorem c2896tr_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tr.values = true := by
  decide +kernel
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c2896tl c2896tr (by decide +kernel) c2896tl_closed c2896tr_closed
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 17372967597
noncomputable def c2897tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4f0f13c3f3c0fc0c3f3f0fc003f0f03cfc0f0c03c000c3c030f00f0c0fc
noncomputable def c2897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ce3c338f00e3cf0bf3c2fc03bf0c200f0830c23c00bf0023c30833c2
noncomputable def c2897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c2897tll c2897tlr
noncomputable def c2897trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0fc033f0c0fcf3f3fcfccf03f00fccf0f3fc3cff3ce0cf38f3ce0c3cc33f3
noncomputable def c2897trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3fffcffc03ff3c3fff0ff0cffcff3fffcfc0f3f3ccfff33f0fcfc30ff
noncomputable def c2897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13119) c2897trl c2897trr
noncomputable def c2897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c2897tl c2897tr
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2897t⟩
theorem c2897tll_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897tll.values = true := by
  decide +kernel
theorem c2897tlr_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897tlr.values = true := by
  decide +kernel
theorem c2897tl_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c2897tll c2897tlr (by decide +kernel) c2897tll_closed c2897tlr_closed
theorem c2897trl_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897trl.values = true := by
  decide +kernel
theorem c2897trr_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897trr.values = true := by
  decide +kernel
theorem c2897tr_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13119) c2897trl c2897trr (by decide +kernel) c2897trl_closed c2897trr_closed
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 2) c2897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c2897tl c2897tr (by decide +kernel) c2897tl_closed c2897tr_closed
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 18624215597
noncomputable def c2898tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c30f3c3c0cf3cf000c3c30fcc3ff0
noncomputable def c2898tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdfff00f133343fc03f0cfcf3f0ffc
noncomputable def c2898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2898tll c2898tlr
noncomputable def c2898trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff3cc3f3ffcff33ff343c2f0cc0f3
noncomputable def c2898trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c2898trl c2898trr
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2898t⟩
theorem c2898tll_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tll.values = true := by
  decide +kernel
theorem c2898tlr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tlr.values = true := by
  decide +kernel
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2898tll c2898tlr (by decide +kernel) c2898tll_closed c2898tlr_closed
theorem c2898trl_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898trl.values = true := by
  decide +kernel
theorem c2898trr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898trr.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c2898trl c2898trr (by decide +kernel) c2898trl_closed c2898trr_closed
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 18624223597
noncomputable def c2899tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c2899tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d0c340f10034c0d3ff3ffc33f3cfc0ff0031
noncomputable def c2899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2899tll c2899tlr
noncomputable def c2899trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f3cc3c2f0cff333f37fcdfc34ccdf3340c2
noncomputable def c2899trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3fffccc3ff0fc0ff
noncomputable def c2899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2899trl c2899trr
noncomputable def c2899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2899tl c2899tr
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2899t⟩
theorem c2899tll_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tll.values = true := by
  decide +kernel
theorem c2899tlr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tlr.values = true := by
  decide +kernel
theorem c2899tl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2899tll c2899tlr (by decide +kernel) c2899tll_closed c2899tlr_closed
theorem c2899trl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899trl.values = true := by
  decide +kernel
theorem c2899trr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899trr.values = true := by
  decide +kernel
theorem c2899tr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2899trl c2899trr (by decide +kernel) c2899trl_closed c2899trr_closed
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2899tl c2899tr (by decide +kernel) c2899tl_closed c2899tr_closed
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 18624295597
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c3003f03fc
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0f0bc330fcccff
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 18624303597
noncomputable def c2901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40f10fc4cfd33f03fc00c3c3003f0ffc
noncomputable def c2901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3ffff43c2f0cccff
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2901t⟩
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  decide +kernel
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 787375597
noncomputable def c2902tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c4f0f1003f00f3c33cf00cfcf3fc3c3f033fc00f30000c3c03030fc0c03c
noncomputable def c2902tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3cc03f30c3cc0fce0ff380cf300f0830cd0f3343f0d3ffc4f00d3fc3433ce
noncomputable def c2902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2902tl c2902tr
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2902t⟩
theorem c2902tl_closed : every (GhostNGram.checkLocal c2902M c2902S 2) c2902tl.values = true := by
  decide +kernel
theorem c2902tr_closed : every (GhostNGram.checkLocal c2902M c2902S 2) c2902tr.values = true := by
  decide +kernel
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 2) c2902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2902tl c2902tr (by decide +kernel) c2902tl_closed c2902tr_closed
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 787391597
noncomputable def c2903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3c2003b00e03c40cd00c0c3003f0ccd
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2903t⟩
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  decide +kernel
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 803391597
noncomputable def c2904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc3f00f100c0c3003f30f1
noncomputable def c2904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc03ecf08fc2ff0b03e
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2904t⟩
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tl.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tr.values = true := by
  decide +kernel
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 819391597
noncomputable def c2905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0ff00f10fc4ff000c0cf00fc00fc
noncomputable def c2905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3fecff80fe3f343c2c0fb0fe
noncomputable def c2905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2905tl c2905tr
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2905t⟩
theorem c2905tl_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tl.values = true := by
  decide +kernel
theorem c2905tr_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905tr.values = true := by
  decide +kernel
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2905tl c2905tr (by decide +kernel) c2905tl_closed c2905tr_closed
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 828991597
noncomputable def c2906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08ccdf33700203c70f100c00fcc3f3c0d
noncomputable def c2906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf33f0bfc2c0fbcf3
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2906t⟩
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  decide +kernel
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 2048199597
noncomputable def c2907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cff3ffcc3f33f0bfc2cfcc3c23337ccd03c403003f30fcc3c73c2
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2907t⟩
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  decide +kernel
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 4608199597
noncomputable def c2908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8ccdf3340f100c00fcc3f30f1
noncomputable def c2908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03cff3ffcc3f3cf08fc2ff0b3f3
noncomputable def c2908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2908tl c2908tr
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2908t⟩
theorem c2908tl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tl.values = true := by
  decide +kernel
theorem c2908tr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tr.values = true := by
  decide +kernel
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2908tl c2908tr (by decide +kernel) c2908tl_closed c2908tr_closed
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 8448199597
noncomputable def c2909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3c20fcc00f03c40cd00c0c3003f0ccd
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2909t⟩
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  decide +kernel
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 14848199597
noncomputable def c2910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc3f00f100c0c3003f30f1
noncomputable def c2910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3cf08fc2ff0b3f3
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2910t⟩
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tl.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tr.values = true := by
  decide +kernel
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 21248199597
noncomputable def c2911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0ff00f10fc4ff000c0cf00fc00fc
noncomputable def c2911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f343c20fcc0ff
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2911t⟩
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tl.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tr.values = true := by
  decide +kernel
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 8448255597
noncomputable def c2912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff033cfcf00fcf3c3ff000c3c30fcc3c3c
noncomputable def c2912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f30fccccf33f4ffd03c4c3d3cf43c2
noncomputable def c2912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2912tl c2912tr
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2912t⟩
theorem c2912tl_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tl.values = true := by
  decide +kernel
theorem c2912tr_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tr.values = true := by
  decide +kernel
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2912tl c2912tr (by decide +kernel) c2912tl_closed c2912tr_closed
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 9728255597
noncomputable def c2913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff3cfc0ff00fc0cf3f3c33f003c3fc3ff033c0030f0c3f30f3c3c3c
noncomputable def c2913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf03cc0c20f083f30ff4f3d33f4c3d0cc40f10cf4ffd
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2913t⟩
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tl.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tr.values = true := by
  decide +kernel
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 21248255597
noncomputable def c2914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc3c233f4ffd0fcc3fcfff00fc00c3c3cf3f00f1
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2914t⟩
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  decide +kernel
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 22528255597
noncomputable def c2915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c3c03f3cfc
noncomputable def c2915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3c233f43fd3ff43f3
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2915t⟩
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tl.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tr.values = true := by
  decide +kernel
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 803471597
noncomputable def c2916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f3f43c2f0f80f100c3c3003f0cfd
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2916t⟩
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  decide +kernel
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 4608279597
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008cfdf3f40f100c00fcc3f30f1
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cff3ffcc3f3cf08fc2ff0b3f3
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 8448279597
noncomputable def c2918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f033c3c20fcfc0f03f00f100c033030f0cfd
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2918t⟩
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  decide +kernel
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 14848279597
noncomputable def c2919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3f43c20fcc0f100c3c3003f0cfd
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2919t⟩
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  decide +kernel
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 21248279597
noncomputable def c2920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffc3f33ff43c2f0fc3f13ff00f133f00300fc00fc0ff0cfd
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2920t⟩
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  decide +kernel
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 22528279597
noncomputable def c2921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0f083f303c403003f0cfd
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2921t⟩
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  decide +kernel
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 25088279597
noncomputable def c2922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0f08cfd3ff43fc00c00fc03c43f3
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2922t⟩
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  decide +kernel
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 838615597
noncomputable def c2923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0fcf30d03343c203f00f100c0c300cc300d
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2923t⟩
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  decide +kernel
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 838695597
noncomputable def c2924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccce3f3b3fdc3f43fd0f083f10ff00f13fc003033c03f003f303d
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2924t⟩
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  decide +kernel
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 16204967597
noncomputable def c2925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc230c40f100c00fcc3f30f1
noncomputable def c2925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3c338ccef33b3f3
noncomputable def c2925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2925tl c2925tr
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2925t⟩
theorem c2925tl_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tl.values = true := by
  decide +kernel
theorem c2925tr_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tr.values = true := by
  decide +kernel
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2925tl c2925tr (by decide +kernel) c2925tl_closed c2925tr_closed
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 854639597
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf13fc433103f03fc03c73f000f333000c3030c3c033c
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccfce33383ce00cc3c23038f020c34c020308f0e
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 5987367597
noncomputable def c2927tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c40fc00c3030f0f30fc
noncomputable def c2927tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbfc233fb3c2f3c4c020f08fc2
noncomputable def c2927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2927tll c2927tlr
noncomputable def c2927trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfccff3ffcc033cff8ffefff83f3
noncomputable def c2927trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2927trl c2927trr
noncomputable def c2927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2927tl c2927tr
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2927t⟩
theorem c2927tll_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tll.values = true := by
  decide +kernel
theorem c2927tlr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tlr.values = true := by
  decide +kernel
theorem c2927tl_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2927tll c2927tlr (by decide +kernel) c2927tll_closed c2927tlr_closed
theorem c2927trl_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927trl.values = true := by
  decide +kernel
theorem c2927trr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927trr.values = true := by
  decide +kernel
theorem c2927tr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2927trl c2927trr (by decide +kernel) c2927trl_closed c2927trr_closed
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2927tl c2927tr (by decide +kernel) c2927tl_closed c2927tr_closed
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
