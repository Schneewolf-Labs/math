import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c4145M : Machine 4 := unpackMachine4 2184643217
noncomputable def c4145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33c3bf320c3bf0e0cc8cc1f3040c100c3030c304f32
noncomputable def c4145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4145t⟩
theorem c4145t_closed : every (GhostNGram.checkLocal c4145M c4145S 1) c4145t.values = true := by
  decide +kernel
noncomputable def c4145 : VerifiedNonhalting4 := ⟨c4145M,
  GhostNGram.check_neverHalts c4145M c4145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4145t_closed)⟩
noncomputable def c4146M : Machine 4 := unpackMachine4 2187843217
noncomputable def c4146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304cc100c30300307cc1
noncomputable def c4146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303cf0ec3c830ecc3bf0e
noncomputable def c4146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4146tl c4146tr
noncomputable def c4146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4146t⟩
theorem c4146tl_closed : every (GhostNGram.checkLocal c4146M c4146S 1) c4146tl.values = true := by
  decide +kernel
theorem c4146tr_closed : every (GhostNGram.checkLocal c4146M c4146S 1) c4146tr.values = true := by
  decide +kernel
theorem c4146t_closed : every (GhostNGram.checkLocal c4146M c4146S 1) c4146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4146tl c4146tr (by decide +kernel) c4146tl_closed c4146tr_closed
noncomputable def c4146 : VerifiedNonhalting4 := ⟨c4146M,
  GhostNGram.check_neverHalts c4146M c4146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4146t_closed)⟩
noncomputable def c4147M : Machine 4 := unpackMachine4 2191043217
noncomputable def c4147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304cc100c30300307cc1
noncomputable def c4147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33cfcf3303c0f3cc38f0efc3b0f3
noncomputable def c4147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c4147tl c4147tr
noncomputable def c4147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4147t⟩
theorem c4147tl_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147tl.values = true := by
  decide +kernel
theorem c4147tr_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147tr.values = true := by
  decide +kernel
theorem c4147t_closed : every (GhostNGram.checkLocal c4147M c4147S 1) c4147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c4147tl c4147tr (by decide +kernel) c4147tl_closed c4147tr_closed
noncomputable def c4147 : VerifiedNonhalting4 := ⟨c4147M,
  GhostNGram.check_neverHalts c4147M c4147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4147t_closed)⟩
noncomputable def c4148M : Machine 4 := unpackMachine4 2197443237
noncomputable def c4148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc13c307c3f0f3fc00c0c03cc3c0f0000c3c03000cc3ccf0
noncomputable def c4148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3c3cf33c03cf30f0cc383f0e3cf04ffc100cc830f3
noncomputable def c4148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c4148tl c4148tr
noncomputable def c4148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4148t⟩
theorem c4148tl_closed : every (GhostNGram.checkLocal c4148M c4148S 2) c4148tl.values = true := by
  decide +kernel
theorem c4148tr_closed : every (GhostNGram.checkLocal c4148M c4148S 2) c4148tr.values = true := by
  decide +kernel
theorem c4148t_closed : every (GhostNGram.checkLocal c4148M c4148S 2) c4148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c4148tl c4148tr (by decide +kernel) c4148tl_closed c4148tr_closed
noncomputable def c4148 : VerifiedNonhalting4 := ⟨c4148M,
  GhostNGram.check_neverHalts c4148M c4148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4148t_closed)⟩
noncomputable def c4149M : Machine 4 := unpackMachine4 2197443257
noncomputable def c4149tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c83c323c307c30100307f0c100c04fc0cff0300c0c000c3c0300f030c301
noncomputable def c4149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03cf0f3fcccc30f3fc3cff30e0cccc330eff0c803323cc38f333
noncomputable def c4149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c4149tl c4149tr
noncomputable def c4149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4149t⟩
theorem c4149tl_closed : every (GhostNGram.checkLocal c4149M c4149S 2) c4149tl.values = true := by
  decide +kernel
theorem c4149tr_closed : every (GhostNGram.checkLocal c4149M c4149S 2) c4149tr.values = true := by
  decide +kernel
theorem c4149t_closed : every (GhostNGram.checkLocal c4149M c4149S 2) c4149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c4149tl c4149tr (by decide +kernel) c4149tl_closed c4149tr_closed
noncomputable def c4149 : VerifiedNonhalting4 := ⟨c4149M,
  GhostNGram.check_neverHalts c4149M c4149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4149t_closed)⟩
noncomputable def c4150M : Machine 4 := unpackMachine4 2197443277
noncomputable def c4150t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f00cc8330e0c3cc00c1000c3c03003030f0c1
noncomputable def c4150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c4150t⟩
theorem c4150t_closed : every (GhostNGram.checkLocal c4150M c4150S 2) c4150t.values = true := by
  decide +kernel
noncomputable def c4150 : VerifiedNonhalting4 := ⟨c4150M,
  GhostNGram.check_neverHalts c4150M c4150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4150t_closed)⟩
noncomputable def c4151M : Machine 4 := unpackMachine4 2197443297
noncomputable def c4151t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c330e00ccc30f300304f0c1000c3c030030300332
noncomputable def c4151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c4151t⟩
theorem c4151t_closed : every (GhostNGram.checkLocal c4151M c4151S 2) c4151t.values = true := by
  decide +kernel
noncomputable def c4151 : VerifiedNonhalting4 := ⟨c4151M,
  GhostNGram.check_neverHalts c4151M c4151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4151t_closed)⟩
noncomputable def c4152M : Machine 4 := unpackMachine4 2197443337
noncomputable def c4152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x304f0c1f0fc3cff003033cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c4152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3c3cf33c03cfc0f0cc383f0e3cf04ffc100cc830f3
noncomputable def c4152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c4152tl c4152tr
noncomputable def c4152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4152t⟩
theorem c4152tl_closed : every (GhostNGram.checkLocal c4152M c4152S 2) c4152tl.values = true := by
  decide +kernel
theorem c4152tr_closed : every (GhostNGram.checkLocal c4152M c4152S 2) c4152tr.values = true := by
  decide +kernel
theorem c4152t_closed : every (GhostNGram.checkLocal c4152M c4152S 2) c4152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c4152tl c4152tr (by decide +kernel) c4152tl_closed c4152tr_closed
noncomputable def c4152 : VerifiedNonhalting4 := ⟨c4152M,
  GhostNGram.check_neverHalts c4152M c4152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4152t_closed)⟩
noncomputable def c4153M : Machine 4 := unpackMachine4 2197443377
noncomputable def c4153tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3300c3033c0cc3c33f000c3030ccc000c
noncomputable def c4153tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32ff0403230cbcc1cf300c13304fc1
noncomputable def c4153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c4153tll c4153tlr
noncomputable def c4153trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccf0efc38c33303bc0e3ccbf32003830e
noncomputable def c4153trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cff3fccccf3f3cfff3
noncomputable def c4153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c4153trl c4153trr
noncomputable def c4153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4153tl c4153tr
noncomputable def c4153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4153t⟩
theorem c4153tll_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153tll.values = true := by
  decide +kernel
theorem c4153tlr_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153tlr.values = true := by
  decide +kernel
theorem c4153tl_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c4153tll c4153tlr (by decide +kernel) c4153tll_closed c4153tlr_closed
theorem c4153trl_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153trl.values = true := by
  decide +kernel
theorem c4153trr_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153trr.values = true := by
  decide +kernel
theorem c4153tr_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c4153trl c4153trr (by decide +kernel) c4153trl_closed c4153trr_closed
theorem c4153t_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4153tl c4153tr (by decide +kernel) c4153tl_closed c4153tr_closed
noncomputable def c4153 : VerifiedNonhalting4 := ⟨c4153M,
  GhostNGram.check_neverHalts c4153M c4153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4153t_closed)⟩
noncomputable def c4154M : Machine 4 := unpackMachine4 2197443397
noncomputable def c4154tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc000cc03333000c30300cc30f0
noncomputable def c4154tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff07cc13f040c1cc330cccf30cc1
noncomputable def c4154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c4154tll c4154tlr
noncomputable def c4154trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3f0ccf33fccc0330c38f0efc38c33
noncomputable def c4154trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cc0f3fcfff3003fc0f
noncomputable def c4154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c4154trl c4154trr
noncomputable def c4154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c4154tl c4154tr
noncomputable def c4154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4154t⟩
theorem c4154tll_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154tll.values = true := by
  decide +kernel
theorem c4154tlr_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154tlr.values = true := by
  decide +kernel
theorem c4154tl_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c4154tll c4154tlr (by decide +kernel) c4154tll_closed c4154tlr_closed
theorem c4154trl_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154trl.values = true := by
  decide +kernel
theorem c4154trr_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154trr.values = true := by
  decide +kernel
theorem c4154tr_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c4154trl c4154trr (by decide +kernel) c4154trl_closed c4154trr_closed
theorem c4154t_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c4154tl c4154tr (by decide +kernel) c4154tl_closed c4154tr_closed
noncomputable def c4154 : VerifiedNonhalting4 := ⟨c4154M,
  GhostNGram.check_neverHalts c4154M c4154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4154t_closed)⟩
noncomputable def c4155M : Machine 4 := unpackMachine4 2197443457
noncomputable def c4155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f01003040c3cf0fc3cff00cc07cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c4155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30f3fc3cf00f0c3cc3cf33f03c0c0e0cc38ffc13f304f3c100cc83f0e
noncomputable def c4155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c4155tl c4155tr
noncomputable def c4155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4155t⟩
theorem c4155tl_closed : every (GhostNGram.checkLocal c4155M c4155S 2) c4155tl.values = true := by
  decide +kernel
theorem c4155tr_closed : every (GhostNGram.checkLocal c4155M c4155S 2) c4155tr.values = true := by
  decide +kernel
theorem c4155t_closed : every (GhostNGram.checkLocal c4155M c4155S 2) c4155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c4155tl c4155tr (by decide +kernel) c4155tl_closed c4155tr_closed
noncomputable def c4155 : VerifiedNonhalting4 := ⟨c4155M,
  GhostNGram.check_neverHalts c4155M c4155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4155t_closed)⟩
noncomputable def c4156M : Machine 4 := unpackMachine4 2197443477
noncomputable def c4156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc800c13c307f0c10f0f0fc3c000c3c030030f3fc3c
noncomputable def c4156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03cf0f3fc3ccf00f3cc3bf30e3cccbf3320cc3830f3
noncomputable def c4156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c4156tl c4156tr
noncomputable def c4156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4156t⟩
theorem c4156tl_closed : every (GhostNGram.checkLocal c4156M c4156S 2) c4156tl.values = true := by
  decide +kernel
theorem c4156tr_closed : every (GhostNGram.checkLocal c4156M c4156S 2) c4156tr.values = true := by
  decide +kernel
theorem c4156t_closed : every (GhostNGram.checkLocal c4156M c4156S 2) c4156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c4156tl c4156tr (by decide +kernel) c4156tl_closed c4156tr_closed
noncomputable def c4156 : VerifiedNonhalting4 := ⟨c4156M,
  GhostNGram.check_neverHalts c4156M c4156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4156t_closed)⟩
noncomputable def c4157M : Machine 4 := unpackMachine4 2197443497
noncomputable def c4157tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc800c13c307f0c10f0f0fc3c000c3c030030f3fc3c
noncomputable def c4157tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03cf0f3fc3ccf00f3cccff3333cc3bf30e0cccc30f3
noncomputable def c4157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c4157tl c4157tr
noncomputable def c4157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4157t⟩
theorem c4157tl_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157tl.values = true := by
  decide +kernel
theorem c4157tr_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157tr.values = true := by
  decide +kernel
theorem c4157t_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c4157tl c4157tr (by decide +kernel) c4157tl_closed c4157tr_closed
noncomputable def c4157 : VerifiedNonhalting4 := ⟨c4157M,
  GhostNGram.check_neverHalts c4157M c4157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4157t_closed)⟩
noncomputable def c4158M : Machine 4 := unpackMachine4 2197443557
noncomputable def c4158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x304f0c1f0fc3cff0030f3cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c4158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3c3cf33c03cfc0f0cc383f0e3cf04ffc100cc830f3
noncomputable def c4158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c4158tl c4158tr
noncomputable def c4158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4158t⟩
theorem c4158tl_closed : every (GhostNGram.checkLocal c4158M c4158S 2) c4158tl.values = true := by
  decide +kernel
theorem c4158tr_closed : every (GhostNGram.checkLocal c4158M c4158S 2) c4158tr.values = true := by
  decide +kernel
theorem c4158t_closed : every (GhostNGram.checkLocal c4158M c4158S 2) c4158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c4158tl c4158tr (by decide +kernel) c4158tl_closed c4158tr_closed
noncomputable def c4158 : VerifiedNonhalting4 := ⟨c4158M,
  GhostNGram.check_neverHalts c4158M c4158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4158t_closed)⟩
noncomputable def c4159M : Machine 4 := unpackMachine4 2197443577
noncomputable def c4159tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f003cc0f0c3cccc30f000c30300cc33f0
noncomputable def c4159tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc10304cc1f3070fcccf0f3cfcf33fc
noncomputable def c4159tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c4159tll c4159tlr
noncomputable def c4159trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33830e3c3bf0ef3c8ff20cc80f233cbff2
noncomputable def c4159trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0ff338cf33fcfc0f
noncomputable def c4159tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4159trl c4159trr
noncomputable def c4159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c4159tl c4159tr
noncomputable def c4159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4159t⟩
theorem c4159tll_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159tll.values = true := by
  decide +kernel
theorem c4159tlr_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159tlr.values = true := by
  decide +kernel
theorem c4159tl_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c4159tll c4159tlr (by decide +kernel) c4159tll_closed c4159tlr_closed
theorem c4159trl_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159trl.values = true := by
  decide +kernel
theorem c4159trr_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159trr.values = true := by
  decide +kernel
theorem c4159tr_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4159trl c4159trr (by decide +kernel) c4159trl_closed c4159trr_closed
theorem c4159t_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c4159tl c4159tr (by decide +kernel) c4159tl_closed c4159tr_closed
noncomputable def c4159 : VerifiedNonhalting4 := ⟨c4159M,
  GhostNGram.check_neverHalts c4159M c4159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4159t_closed)⟩
noncomputable def c4160M : Machine 4 := unpackMachine4 2197443597
noncomputable def c4160tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f003cc0f30f000c3030ccc33f0
noncomputable def c4160tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f04cc1f3073fc0cf333cc3f00c1
noncomputable def c4160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c4160tll c4160tlr
noncomputable def c4160trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf3f3cff0e0cc830e3c380f3
noncomputable def c4160trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3cccff33ff0f303fc0f3c3c0cf
noncomputable def c4160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c4160trl c4160trr
noncomputable def c4160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c4160tl c4160tr
noncomputable def c4160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4160t⟩
theorem c4160tll_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tll.values = true := by
  decide +kernel
theorem c4160tlr_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tlr.values = true := by
  decide +kernel
theorem c4160tl_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c4160tll c4160tlr (by decide +kernel) c4160tll_closed c4160tlr_closed
theorem c4160trl_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160trl.values = true := by
  decide +kernel
theorem c4160trr_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160trr.values = true := by
  decide +kernel
theorem c4160tr_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c4160trl c4160trr (by decide +kernel) c4160trl_closed c4160trr_closed
theorem c4160t_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c4160tl c4160tr (by decide +kernel) c4160tl_closed c4160tr_closed
noncomputable def c4160 : VerifiedNonhalting4 := ⟨c4160M,
  GhostNGram.check_neverHalts c4160M c4160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4160t_closed)⟩
noncomputable def c4161M : Machine 4 := unpackMachine4 2200651217
noncomputable def c4161tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c103307c3f0f3fc000c103cc3c0f0000c3c03000cc3ccf0
noncomputable def c4161tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3c3cf33c03cf30f0cc383f0e3ff040c0d00cc830f3
noncomputable def c4161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c4161tl c4161tr
noncomputable def c4161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4161t⟩
theorem c4161tl_closed : every (GhostNGram.checkLocal c4161M c4161S 2) c4161tl.values = true := by
  decide +kernel
theorem c4161tr_closed : every (GhostNGram.checkLocal c4161M c4161S 2) c4161tr.values = true := by
  decide +kernel
theorem c4161t_closed : every (GhostNGram.checkLocal c4161M c4161S 2) c4161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c4161tl c4161tr (by decide +kernel) c4161tl_closed c4161tr_closed
noncomputable def c4161 : VerifiedNonhalting4 := ⟨c4161M,
  GhostNGram.check_neverHalts c4161M c4161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4161t_closed)⟩
noncomputable def c4162M : Machine 4 := unpackMachine4 2200659217
noncomputable def c4162tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c83c323f0340c0d0f037fc0d3c307c301003040301000c3c03030c07f0c1
noncomputable def c4162tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03cf0f3fcccc30f3fc3cff30e0cccc330eff0c803323cc38f333
noncomputable def c4162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c4162tl c4162tr
noncomputable def c4162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4162t⟩
theorem c4162tl_closed : every (GhostNGram.checkLocal c4162M c4162S 2) c4162tl.values = true := by
  decide +kernel
theorem c4162tr_closed : every (GhostNGram.checkLocal c4162M c4162S 2) c4162tr.values = true := by
  decide +kernel
theorem c4162t_closed : every (GhostNGram.checkLocal c4162M c4162S 2) c4162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c4162tl c4162tr (by decide +kernel) c4162tl_closed c4162tr_closed
noncomputable def c4162 : VerifiedNonhalting4 := ⟨c4162M,
  GhostNGram.check_neverHalts c4162M c4162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4162t_closed)⟩
noncomputable def c4163M : Machine 4 := unpackMachine4 2200667217
noncomputable def c4163t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f00cc8330e0c3ccf0c1000c3c030003040c0d
noncomputable def c4163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c4163t⟩
theorem c4163t_closed : every (GhostNGram.checkLocal c4163M c4163S 2) c4163t.values = true := by
  decide +kernel
noncomputable def c4163 : VerifiedNonhalting4 := ⟨c4163M,
  GhostNGram.check_neverHalts c4163M c4163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4163t_closed)⟩
noncomputable def c4164M : Machine 4 := unpackMachine4 2200675217
noncomputable def c4164t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c330e00ccc30f33c3040c0d000c3c030003040332
noncomputable def c4164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c4164t⟩
theorem c4164t_closed : every (GhostNGram.checkLocal c4164M c4164S 2) c4164t.values = true := by
  decide +kernel
noncomputable def c4164 : VerifiedNonhalting4 := ⟨c4164M,
  GhostNGram.check_neverHalts c4164M c4164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4164t_closed)⟩
noncomputable def c4165M : Machine 4 := unpackMachine4 2200691217
noncomputable def c4165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c304fcc1f0fc3cff000307cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c4165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3c3cf33c03cfc0f0cc383f0e3ff040c0d00cc830f3
noncomputable def c4165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c4165tl c4165tr
noncomputable def c4165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4165t⟩
theorem c4165tl_closed : every (GhostNGram.checkLocal c4165M c4165S 2) c4165tl.values = true := by
  decide +kernel
theorem c4165tr_closed : every (GhostNGram.checkLocal c4165M c4165S 2) c4165tr.values = true := by
  decide +kernel
theorem c4165t_closed : every (GhostNGram.checkLocal c4165M c4165S 2) c4165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c4165tl c4165tr (by decide +kernel) c4165tl_closed c4165tr_closed
noncomputable def c4165 : VerifiedNonhalting4 := ⟨c4165M,
  GhostNGram.check_neverHalts c4165M c4165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4165t_closed)⟩
noncomputable def c4166M : Machine 4 := unpackMachine4 2200699217
noncomputable def c4166tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1d7294a4d4eb6ca52935000f294a4b40758003b216c56000ec84003d25292d00012949c740004a4e20100016a388062b4000018000000000600eb400001800000000c8040000ed471d
noncomputable def c4166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ad68ed494500000190e08eb68ed49455b5b6a4a4d5ad6da929355b5a3b52515ad6d25293501d76a4a4d4eb6d2529356b5b294a4d4075d2529355b5b494a4d4eb6da92935
noncomputable def c4166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569485826357) c4166tll c4166tlr
noncomputable def c4166trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x758ed46bb3adb2949b2c075ca526bb000f293964c003da8e59301d74949aec075800040f6c56000103d6d88076a2e00014710e080038076a2e6b6201da8b80038003593
noncomputable def c4166trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16d880035db6b62000d76ceb680768d35b5a3b51b2dad68ed46cb6b5a01da34ceb6da926cb5b5b6a49b2d6d6d2526cb6b5b2949b2ceb6d2526cb6b5b4949b2dad6da926cb
noncomputable def c4166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569485825739) c4166trl c4166trr
noncomputable def c4166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77349762) c4166tl c4166tr
noncomputable def c4166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x761da96a4a9294a52b51d29380018000), (unpackWindows 9 3 5 0x35b15b62d6b56d69d6d6c5603ac0038000), c4166t⟩
theorem c4166tll_closed : every (GhostNGram.checkLocal c4166M c4166S 2) c4166tll.values = true := by
  decide +kernel
theorem c4166tlr_closed : every (GhostNGram.checkLocal c4166M c4166S 2) c4166tlr.values = true := by
  decide +kernel
theorem c4166tl_closed : every (GhostNGram.checkLocal c4166M c4166S 2) c4166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569485826357) c4166tll c4166tlr (by decide +kernel) c4166tll_closed c4166tlr_closed
theorem c4166trl_closed : every (GhostNGram.checkLocal c4166M c4166S 2) c4166trl.values = true := by
  decide +kernel
theorem c4166trr_closed : every (GhostNGram.checkLocal c4166M c4166S 2) c4166trr.values = true := by
  decide +kernel
theorem c4166tr_closed : every (GhostNGram.checkLocal c4166M c4166S 2) c4166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569485825739) c4166trl c4166trr (by decide +kernel) c4166trl_closed c4166trr_closed
theorem c4166t_closed : every (GhostNGram.checkLocal c4166M c4166S 2) c4166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77349762) c4166tl c4166tr (by decide +kernel) c4166tl_closed c4166tr_closed
noncomputable def c4166 : VerifiedNonhalting4 := ⟨c4166M,
  GhostNGram.check_neverHalts c4166M c4166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4166t_closed)⟩
noncomputable def c4167M : Machine 4 := unpackMachine4 2200707217
noncomputable def c4167tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6c5b49525140758003b216c56000ec84076d2549450000000c804000525471d00000000600eb400001808ad000006000000ed471d
noncomputable def c4167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xed8ca92a363b6201da8ba2d88076a2e000f2a4a8d80005a8e3826c5a3b52514000006438200012a38e080038076a2e
noncomputable def c4167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31825152325) c4167tll c4167tlr
noncomputable def c4167trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8b634951b2c003d2546bb000e3b51aeced8d2546cb01d6000103db15800040f000f6a4a8d8ed8da92a368b636a4a8d80038003593
noncomputable def c4167trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22d880035db01da01da34db1680768d33b62000d76c076da928d38b623b51b2c076ca928d36c5b2a4a34db16da928d3
noncomputable def c4167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020204500683) c4167trl c4167trr
noncomputable def c4167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394656680502) c4167tl c4167tr
noncomputable def c4167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d876a5254b5252a480018000), (unpackWindows 8 3 5 0x8b6276c5b1680ed6c5603ac0038000), c4167t⟩
theorem c4167tll_closed : every (GhostNGram.checkLocal c4167M c4167S 2) c4167tll.values = true := by
  decide +kernel
theorem c4167tlr_closed : every (GhostNGram.checkLocal c4167M c4167S 2) c4167tlr.values = true := by
  decide +kernel
theorem c4167tl_closed : every (GhostNGram.checkLocal c4167M c4167S 2) c4167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31825152325) c4167tll c4167tlr (by decide +kernel) c4167tll_closed c4167tlr_closed
theorem c4167trl_closed : every (GhostNGram.checkLocal c4167M c4167S 2) c4167trl.values = true := by
  decide +kernel
theorem c4167trr_closed : every (GhostNGram.checkLocal c4167M c4167S 2) c4167trr.values = true := by
  decide +kernel
theorem c4167tr_closed : every (GhostNGram.checkLocal c4167M c4167S 2) c4167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020204500683) c4167trl c4167trr (by decide +kernel) c4167trl_closed c4167trr_closed
theorem c4167t_closed : every (GhostNGram.checkLocal c4167M c4167S 2) c4167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394656680502) c4167tl c4167tr (by decide +kernel) c4167tl_closed c4167tr_closed
noncomputable def c4167 : VerifiedNonhalting4 := ⟨c4167M,
  GhostNGram.check_neverHalts c4167M c4167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4167t_closed)⟩
noncomputable def c4168M : Machine 4 := unpackMachine4 2200715217
noncomputable def c4168tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1c3e05040100000070f81c1004d64d2838178177035934a5e05e05dc000000000000c40100025e00381c3da000077a05e070f680000000000000c0001cd2800000030045934a0000000c00d64d28000381770
noncomputable def c4168tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0xf814107020000003e07041c08000024381c3e0790000075e070f81e40000000003107021cd64d81781780a400094400e071a650001cd00000380a494593400000e0291cd64d00381780a400073605e071a65
noncomputable def c4168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 235344413) c4168tll c4168tlr
noncomputable def c4168trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x1dc3e050d1300000770f81c344c000734000000a0f25164d000000283c00001c00000cd130073590e05e070d801cd65781781c3600000081c3e0709800001c000381c360094590000e070d8000000381c48903
noncomputable def c4168trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x73595e070f360c000736070f81973009459000003360c01cd64381c3cd8300000900381c452c000736070f819531cd64d00381c28fc73593605e070a3f0000090e071a791c000944000381973
noncomputable def c4168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2025106873911) c4168trl c4168trr
noncomputable def c4168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 139334259742) c4168tl c4168tr
noncomputable def c4168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 6 0x5e05e00e05e081c3e00000e081781c70f81c00381c81781700381770f8145e070f0e070f000003000000), (unpackWindows 9 4 6 0x945900735900025125164d1cd64d0001cd000009000007000000), c4168t⟩
theorem c4168tll_closed : every (GhostNGram.checkLocal c4168M c4168S 3) c4168tll.values = true := by
  decide +kernel
theorem c4168tlr_closed : every (GhostNGram.checkLocal c4168M c4168S 3) c4168tlr.values = true := by
  decide +kernel
theorem c4168tl_closed : every (GhostNGram.checkLocal c4168M c4168S 3) c4168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 235344413) c4168tll c4168tlr (by decide +kernel) c4168tll_closed c4168tlr_closed
theorem c4168trl_closed : every (GhostNGram.checkLocal c4168M c4168S 3) c4168trl.values = true := by
  decide +kernel
theorem c4168trr_closed : every (GhostNGram.checkLocal c4168M c4168S 3) c4168trr.values = true := by
  decide +kernel
theorem c4168tr_closed : every (GhostNGram.checkLocal c4168M c4168S 3) c4168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2025106873911) c4168trl c4168trr (by decide +kernel) c4168trl_closed c4168trr_closed
theorem c4168t_closed : every (GhostNGram.checkLocal c4168M c4168S 3) c4168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 139334259742) c4168tl c4168tr (by decide +kernel) c4168tl_closed c4168tr_closed
noncomputable def c4168 : VerifiedNonhalting4 := ⟨c4168M,
  GhostNGram.check_neverHalts c4168M c4168S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4168t_closed)⟩
noncomputable def c4169M : Machine 4 := unpackMachine4 2200739217
noncomputable def c4169tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9ad6000f084003c20caad00003c59e740758003c215ad6000f084000420c201000188308056b4000018000000000600eb400001800000000c804000420c79d
noncomputable def c4169tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17358f16aad3ae63c5aab4eb9e20caad5ad63c5aab66b58f16aad5ad78832ab66b5e20caad9ad70832ab5735c20caad3ae70832ab5735e20caad
noncomputable def c4169tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560618781357) c4169tlll c4169tllr
noncomputable def c4169tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26bae2108315ceb88420c407ae2108313aeb88420c56bae2108319aeb08420c573ac21083101eb08420c4ebac2108315aeb08420c4007e210831
noncomputable def c4169tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6438200010610e096ba80788599aea01e216573a807885901d70832b34075e20cacd5aea3c420c66ba8f108315cea3c420c40078078859
noncomputable def c4169tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1012151683121) c4169tlrl c4169tlrr
noncomputable def c4169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2082539569) c4169tll c4169tlr
noncomputable def c4169trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3ae70841958075e2106565ad7084195a6b5c2106565cd708419580000f1063e000f08419597358078b2e5ad601e2cba6b58078b2e000108418f8075c210656
noncomputable def c4169trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b5800040f000e000d64ceb98f1065601d6000103d6b5800040f5ad63c4195a6b58f106569ad78841959735e2106563ae788419597358f10656
noncomputable def c4169trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560652351062) c4169trll c4169trlr
noncomputable def c4169trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b5e2105c35cd7884170d735c2105c33ae7084170d6b5e2105c301d63c426cd6b5c2105c3000f883164c075c2109b301d788426ce6b5c2105c3
noncomputable def c4169trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b580035e35cd6000d78d73580785c33ae601e170d6b580035e33ae63c4170d6b580785c35ad63c4170e6b58f105c35cd63c4170e6b580785c3
noncomputable def c4169trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1011970278851) c4169trrl c4169trrr
noncomputable def c4169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1008780691) c4169trl c4169trr
noncomputable def c4169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940018478) c4169tl c4169tr
noncomputable def c4169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf03c431084210c41908300018000), (unpackWindows 7 3 5 0x75cd735cd6b5ad603ac0038000), c4169t⟩
theorem c4169tlll_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169tlll.values = true := by
  decide +kernel
theorem c4169tllr_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169tllr.values = true := by
  decide +kernel
theorem c4169tll_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560618781357) c4169tlll c4169tllr (by decide +kernel) c4169tlll_closed c4169tllr_closed
theorem c4169tlrl_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169tlrl.values = true := by
  decide +kernel
theorem c4169tlrr_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169tlrr.values = true := by
  decide +kernel
theorem c4169tlr_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1012151683121) c4169tlrl c4169tlrr (by decide +kernel) c4169tlrl_closed c4169tlrr_closed
theorem c4169tl_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2082539569) c4169tll c4169tlr (by decide +kernel) c4169tll_closed c4169tlr_closed
theorem c4169trll_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169trll.values = true := by
  decide +kernel
theorem c4169trlr_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169trlr.values = true := by
  decide +kernel
theorem c4169trl_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560652351062) c4169trll c4169trlr (by decide +kernel) c4169trll_closed c4169trlr_closed
theorem c4169trrl_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169trrl.values = true := by
  decide +kernel
theorem c4169trrr_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169trrr.values = true := by
  decide +kernel
theorem c4169trr_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1011970278851) c4169trrl c4169trrr (by decide +kernel) c4169trrl_closed c4169trrr_closed
theorem c4169tr_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1008780691) c4169trl c4169trr (by decide +kernel) c4169trl_closed c4169trr_closed
theorem c4169t_closed : every (GhostNGram.checkLocal c4169M c4169S 2) c4169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940018478) c4169tl c4169tr (by decide +kernel) c4169tl_closed c4169tr_closed
noncomputable def c4169 : VerifiedNonhalting4 := ⟨c4169M,
  GhostNGram.check_neverHalts c4169M c4169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4169t_closed)⟩
noncomputable def c4170M : Machine 4 := unpackMachine4 2200747217
noncomputable def c4170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc83c3d3f0f7fc3d3c307f0c1000c3c030003040c3d
noncomputable def c4170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03cf0f3fc3ccf00f3cc3bf30e3cccbf3320cc3830f3
noncomputable def c4170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c4170tl c4170tr
noncomputable def c4170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4170t⟩
theorem c4170tl_closed : every (GhostNGram.checkLocal c4170M c4170S 2) c4170tl.values = true := by
  decide +kernel
theorem c4170tr_closed : every (GhostNGram.checkLocal c4170M c4170S 2) c4170tr.values = true := by
  decide +kernel
theorem c4170t_closed : every (GhostNGram.checkLocal c4170M c4170S 2) c4170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c4170tl c4170tr (by decide +kernel) c4170tl_closed c4170tr_closed
noncomputable def c4170 : VerifiedNonhalting4 := ⟨c4170M,
  GhostNGram.check_neverHalts c4170M c4170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4170t_closed)⟩
noncomputable def c4171M : Machine 4 := unpackMachine4 2200755217
noncomputable def c4171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc83c3d3f0f7fc3d3c307f0c1000c3c030003040c3d
noncomputable def c4171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03cf0f3fc3ccf00f3cccff3333cc3bf30e0cccc30f3
noncomputable def c4171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c4171tl c4171tr
noncomputable def c4171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4171t⟩
theorem c4171tl_closed : every (GhostNGram.checkLocal c4171M c4171S 2) c4171tl.values = true := by
  decide +kernel
theorem c4171tr_closed : every (GhostNGram.checkLocal c4171M c4171S 2) c4171tr.values = true := by
  decide +kernel
theorem c4171t_closed : every (GhostNGram.checkLocal c4171M c4171S 2) c4171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c4171tl c4171tr (by decide +kernel) c4171tl_closed c4171tr_closed
noncomputable def c4171 : VerifiedNonhalting4 := ⟨c4171M,
  GhostNGram.check_neverHalts c4171M c4171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4171t_closed)⟩
noncomputable def c4172M : Machine 4 := unpackMachine4 2200779217
noncomputable def c4172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c304fcc1f0fc3cff000307cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c4172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30f3fc3c3cf33c03cfc0f0cc383f0e3ff040c3d00cc830f3
noncomputable def c4172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c4172tl c4172tr
noncomputable def c4172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4172t⟩
theorem c4172tl_closed : every (GhostNGram.checkLocal c4172M c4172S 2) c4172tl.values = true := by
  decide +kernel
theorem c4172tr_closed : every (GhostNGram.checkLocal c4172M c4172S 2) c4172tr.values = true := by
  decide +kernel
theorem c4172t_closed : every (GhostNGram.checkLocal c4172M c4172S 2) c4172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c4172tl c4172tr (by decide +kernel) c4172tl_closed c4172tr_closed
noncomputable def c4172 : VerifiedNonhalting4 := ⟨c4172M,
  GhostNGram.check_neverHalts c4172M c4172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4172t_closed)⟩
noncomputable def c4173M : Machine 4 := unpackMachine4 2203843217
noncomputable def c4173tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x421061e00003941878000006438200010830e080004a0c3820000000c804075800392100000000600eb400001807ad00000601ef58003921
noncomputable def c4173tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7bdf28420f8003ca1083e01df28420f8ef7ca1083e01df08420f8ef7c21083e3bde01ca0b9ef7807282e000f08420f9ef7c21083e
noncomputable def c4173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939993134) c4173tll c4173tlr
noncomputable def c4173trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef7c2107c37bdf0841f0c003ca107b3000e3941ecc077c2107c37bd6000103c00380035933bde39420f9ef78e5083e01d6000103c003c2107b3
noncomputable def c4173trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7bde000d72cef780727c37bde01c9f0cef780035cb3bde3941f0def78e507c33bdf2841f0def7ca107c301de3941f0c07780727c3
noncomputable def c4173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32155699139) c4173trl c4173trr
noncomputable def c4173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32093046846) c4173tl c4173tr
noncomputable def c4173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x390e50942108400018000), (unpackWindows 7 3 5 0xf7bcef780ef7bd603ac0038000), c4173t⟩
theorem c4173tll_closed : every (GhostNGram.checkLocal c4173M c4173S 2) c4173tll.values = true := by
  decide +kernel
theorem c4173tlr_closed : every (GhostNGram.checkLocal c4173M c4173S 2) c4173tlr.values = true := by
  decide +kernel
theorem c4173tl_closed : every (GhostNGram.checkLocal c4173M c4173S 2) c4173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939993134) c4173tll c4173tlr (by decide +kernel) c4173tll_closed c4173tlr_closed
theorem c4173trl_closed : every (GhostNGram.checkLocal c4173M c4173S 2) c4173trl.values = true := by
  decide +kernel
theorem c4173trr_closed : every (GhostNGram.checkLocal c4173M c4173S 2) c4173trr.values = true := by
  decide +kernel
theorem c4173tr_closed : every (GhostNGram.checkLocal c4173M c4173S 2) c4173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32155699139) c4173trl c4173trr (by decide +kernel) c4173trl_closed c4173trr_closed
theorem c4173t_closed : every (GhostNGram.checkLocal c4173M c4173S 2) c4173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32093046846) c4173tl c4173tr (by decide +kernel) c4173tl_closed c4173tr_closed
noncomputable def c4173 : VerifiedNonhalting4 := ⟨c4173M,
  GhostNGram.check_neverHalts c4173M c4173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4173t_closed)⟩
noncomputable def c4174M : Machine 4 := unpackMachine4 2207043217
noncomputable def c4174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c103307c3f0f3fc000c103cc3c0f0000c3c03000cc3ccf0
noncomputable def c4174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3cf00f0303cf30f0fc3830f33ff0403320cc383cf3
noncomputable def c4174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c4174tl c4174tr
noncomputable def c4174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4174t⟩
theorem c4174tl_closed : every (GhostNGram.checkLocal c4174M c4174S 2) c4174tl.values = true := by
  decide +kernel
theorem c4174tr_closed : every (GhostNGram.checkLocal c4174M c4174S 2) c4174tr.values = true := by
  decide +kernel
theorem c4174t_closed : every (GhostNGram.checkLocal c4174M c4174S 2) c4174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c4174tl c4174tr (by decide +kernel) c4174tl_closed c4174tr_closed
noncomputable def c4174 : VerifiedNonhalting4 := ⟨c4174M,
  GhostNGram.check_neverHalts c4174M c4174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4174t_closed)⟩
noncomputable def c4175M : Machine 4 := unpackMachine4 2213459217
noncomputable def c4175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cd0337cc100370cdc3040010304cf000c3030f3c0cc1
noncomputable def c4175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf330ccf3efcfbc330cf8f32fcc833200cb032cccb33e
noncomputable def c4175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c4175tl c4175tr
noncomputable def c4175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4175t⟩
theorem c4175tl_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175tl.values = true := by
  decide +kernel
theorem c4175tr_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175tr.values = true := by
  decide +kernel
theorem c4175t_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c4175tl c4175tr (by decide +kernel) c4175tl_closed c4175tr_closed
noncomputable def c4175 : VerifiedNonhalting4 := ⟨c4175M,
  GhostNGram.check_neverHalts c4175M c4175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4175t_closed)⟩
noncomputable def c4176M : Machine 4 := unpackMachine4 2213539217
noncomputable def c4176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f40c13307cc133c3cf000c3030f0c3c01
noncomputable def c4176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f03c33e3cfbf3e0cc8c3e0ff4ffdfff7c3e
noncomputable def c4176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4176tl c4176tr
noncomputable def c4176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4176t⟩
theorem c4176tl_closed : every (GhostNGram.checkLocal c4176M c4176S 1) c4176tl.values = true := by
  decide +kernel
theorem c4176tr_closed : every (GhostNGram.checkLocal c4176M c4176S 1) c4176tr.values = true := by
  decide +kernel
theorem c4176t_closed : every (GhostNGram.checkLocal c4176M c4176S 1) c4176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4176tl c4176tr (by decide +kernel) c4176tl_closed c4176tr_closed
noncomputable def c4176 : VerifiedNonhalting4 := ⟨c4176M,
  GhostNGram.check_neverHalts c4176M c4176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4176t_closed)⟩
noncomputable def c4177M : Machine 4 := unpackMachine4 2216643217
noncomputable def c4177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f03c33e3cfbf3e3307cc100c30300304332
noncomputable def c4177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4177t⟩
theorem c4177t_closed : every (GhostNGram.checkLocal c4177M c4177S 1) c4177t.values = true := by
  decide +kernel
noncomputable def c4177 : VerifiedNonhalting4 := ⟨c4177M,
  GhostNGram.check_neverHalts c4177M c4177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4177t_closed)⟩
noncomputable def c4178M : Machine 4 := unpackMachine4 2219843217
noncomputable def c4178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f03cf3ef3c833efcfbcc10cc80c100c30303304cf2
noncomputable def c4178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4178t⟩
theorem c4178t_closed : every (GhostNGram.checkLocal c4178M c4178S 1) c4178t.values = true := by
  decide +kernel
noncomputable def c4178 : VerifiedNonhalting4 := ⟨c4178M,
  GhostNGram.check_neverHalts c4178M c4178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4178t_closed)⟩
noncomputable def c4179M : Machine 4 := unpackMachine4 2223043217
noncomputable def c4179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfc0f3cfbf3e33cfcc10cc80c100c3030330433e
noncomputable def c4179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4179t⟩
theorem c4179t_closed : every (GhostNGram.checkLocal c4179M c4179S 1) c4179t.values = true := by
  decide +kernel
noncomputable def c4179 : VerifiedNonhalting4 := ⟨c4179M,
  GhostNGram.check_neverHalts c4179M c4179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4179t_closed)⟩
noncomputable def c4180M : Machine 4 := unpackMachine4 2229443237
noncomputable def c4180tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3330030c30c33c30c003c300f0000c30030f00c3c00c
noncomputable def c4180tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f07f0c100f04c3c130307c0c13f333fccc00304f0c1
noncomputable def c4180tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c4180tll c4180tlr
noncomputable def c4180trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfbff320ccf8f33e03cc83f320ccc8f332fccc8ff32
noncomputable def c4180trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf3c03ff00f3c33cf3f33c3cff0f30cfcff3f3
noncomputable def c4180tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c4180trl c4180trr
noncomputable def c4180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c4180tl c4180tr
noncomputable def c4180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcf0fc300), c4180t⟩
theorem c4180tll_closed : every (GhostNGram.checkLocal c4180M c4180S 2) c4180tll.values = true := by
  decide +kernel
theorem c4180tlr_closed : every (GhostNGram.checkLocal c4180M c4180S 2) c4180tlr.values = true := by
  decide +kernel
theorem c4180tl_closed : every (GhostNGram.checkLocal c4180M c4180S 2) c4180tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c4180tll c4180tlr (by decide +kernel) c4180tll_closed c4180tlr_closed
theorem c4180trl_closed : every (GhostNGram.checkLocal c4180M c4180S 2) c4180trl.values = true := by
  decide +kernel
theorem c4180trr_closed : every (GhostNGram.checkLocal c4180M c4180S 2) c4180trr.values = true := by
  decide +kernel
theorem c4180tr_closed : every (GhostNGram.checkLocal c4180M c4180S 2) c4180tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c4180trl c4180trr (by decide +kernel) c4180trl_closed c4180trr_closed
theorem c4180t_closed : every (GhostNGram.checkLocal c4180M c4180S 2) c4180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c4180tl c4180tr (by decide +kernel) c4180tl_closed c4180tr_closed
noncomputable def c4180 : VerifiedNonhalting4 := ⟨c4180M,
  GhostNGram.check_neverHalts c4180M c4180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4180t_closed)⟩
noncomputable def c4181M : Machine 4 := unpackMachine4 2229443277
noncomputable def c4181tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3503d4d7400002f575c0a35001ea9328d44d7aa4c00003d660700002f5981c000000006028d400001803bd000006000000f575c0
noncomputable def c4181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dfa9af4851468003d2101de000f485146ea6bd213bd135ea9700000003201a350bd4d740ef42f535d03bd001ea9700006aeb201
noncomputable def c4181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1027586995664) c4181tll c4181tlr
noncomputable def c4181trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6a28000dba8003cd7acbe002001eaf980084d7abe66a2935ea6d9e8a4d7a9b600017590e09a8a007a9b67a2801ea6d8003807acbe
noncomputable def c4181trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1debd5d0bd1468f5342f451abd4d0bc0778f5742f01de000103c00380037936a29a9adba9e8a6a6b6ea451a000103c003eaeb793
noncomputable def c4181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2098628409066) c4181trl c4181trr
noncomputable def c4181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c4181tl c4181tr
noncomputable def c4181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26bd007a5eae3d5d7a98f53d5d7a9ac0018000), (unpackWindows 8 3 5 0x7a28d450077a28d3bd146a00038000), c4181t⟩
theorem c4181tll_closed : every (GhostNGram.checkLocal c4181M c4181S 2) c4181tll.values = true := by
  decide +kernel
theorem c4181tlr_closed : every (GhostNGram.checkLocal c4181M c4181S 2) c4181tlr.values = true := by
  decide +kernel
theorem c4181tl_closed : every (GhostNGram.checkLocal c4181M c4181S 2) c4181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1027586995664) c4181tll c4181tlr (by decide +kernel) c4181tll_closed c4181tlr_closed
theorem c4181trl_closed : every (GhostNGram.checkLocal c4181M c4181S 2) c4181trl.values = true := by
  decide +kernel
theorem c4181trr_closed : every (GhostNGram.checkLocal c4181M c4181S 2) c4181trr.values = true := by
  decide +kernel
theorem c4181tr_closed : every (GhostNGram.checkLocal c4181M c4181S 2) c4181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2098628409066) c4181trl c4181trr (by decide +kernel) c4181trl_closed c4181trr_closed
theorem c4181t_closed : every (GhostNGram.checkLocal c4181M c4181S 2) c4181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c4181tl c4181tr (by decide +kernel) c4181tl_closed c4181tr_closed
noncomputable def c4181 : VerifiedNonhalting4 := ⟨c4181M,
  GhostNGram.check_neverHalts c4181M c4181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4181t_closed)⟩
noncomputable def c4182M : Machine 4 := unpackMachine4 2229443297
noncomputable def c4182tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcccff3303ccc33333cccccf333c00c0333000f0000c3c030c03c30ccc
noncomputable def c4182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf32c3cc8c33200ccb0332f0ccb03c130f07f0c1c0304f0c100f07c3c1
noncomputable def c4182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c4182tll c4182tlr
noncomputable def c4182trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf033fc0cf00333ccfbf33e0c0cfff320ccfb3f32f3cc83f323fccb333e
noncomputable def c4182trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cfc0c3cc30ff0c3ff3f33c03f33f3cc3cc33f33cfcc030f
noncomputable def c4182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c4182trl c4182trr
noncomputable def c4182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c4182tl c4182tr
noncomputable def c4182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4182t⟩
theorem c4182tll_closed : every (GhostNGram.checkLocal c4182M c4182S 2) c4182tll.values = true := by
  decide +kernel
theorem c4182tlr_closed : every (GhostNGram.checkLocal c4182M c4182S 2) c4182tlr.values = true := by
  decide +kernel
theorem c4182tl_closed : every (GhostNGram.checkLocal c4182M c4182S 2) c4182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c4182tll c4182tlr (by decide +kernel) c4182tll_closed c4182tlr_closed
theorem c4182trl_closed : every (GhostNGram.checkLocal c4182M c4182S 2) c4182trl.values = true := by
  decide +kernel
theorem c4182trr_closed : every (GhostNGram.checkLocal c4182M c4182S 2) c4182trr.values = true := by
  decide +kernel
theorem c4182tr_closed : every (GhostNGram.checkLocal c4182M c4182S 2) c4182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c4182trl c4182trr (by decide +kernel) c4182trl_closed c4182trr_closed
theorem c4182t_closed : every (GhostNGram.checkLocal c4182M c4182S 2) c4182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c4182tl c4182tr (by decide +kernel) c4182tl_closed c4182tr_closed
noncomputable def c4182 : VerifiedNonhalting4 := ⟨c4182M,
  GhostNGram.check_neverHalts c4182M c4182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4182t_closed)⟩
noncomputable def c4183M : Machine 4 := unpackMachine4 2229443337
noncomputable def c4183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c307cff00333000c1f03c3ccf0000c3c03000cc3c3f0
noncomputable def c4183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3c3cf33c03cf30f0ccf83f3e3cf04ffc100cc830f3
noncomputable def c4183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c4183tl c4183tr
noncomputable def c4183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4183t⟩
theorem c4183tl_closed : every (GhostNGram.checkLocal c4183M c4183S 2) c4183tl.values = true := by
  decide +kernel
theorem c4183tr_closed : every (GhostNGram.checkLocal c4183M c4183S 2) c4183tr.values = true := by
  decide +kernel
theorem c4183t_closed : every (GhostNGram.checkLocal c4183M c4183S 2) c4183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c4183tl c4183tr (by decide +kernel) c4183tl_closed c4183tr_closed
noncomputable def c4183 : VerifiedNonhalting4 := ⟨c4183M,
  GhostNGram.check_neverHalts c4183M c4183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4183t_closed)⟩
noncomputable def c4184M : Machine 4 := unpackMachine4 2229443377
noncomputable def c4184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccfc300ccc300f000c3030ccc30f0
noncomputable def c4184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f07cc10f040c13333ccccf30cc1
noncomputable def c4184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c4184tll c4184tlr
noncomputable def c4184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cf8f3efcf8f3230cbc320ccbf32
noncomputable def c4184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff333cfcf33fcfc0f
noncomputable def c4184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c4184trl c4184trr
noncomputable def c4184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c4184tl c4184tr
noncomputable def c4184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4184t⟩
theorem c4184tll_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184tll.values = true := by
  decide +kernel
theorem c4184tlr_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184tlr.values = true := by
  decide +kernel
theorem c4184tl_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c4184tll c4184tlr (by decide +kernel) c4184tll_closed c4184tlr_closed
theorem c4184trl_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184trl.values = true := by
  decide +kernel
theorem c4184trr_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184trr.values = true := by
  decide +kernel
theorem c4184tr_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c4184trl c4184trr (by decide +kernel) c4184trl_closed c4184trr_closed
theorem c4184t_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c4184tl c4184tr (by decide +kernel) c4184tl_closed c4184tr_closed
noncomputable def c4184 : VerifiedNonhalting4 := ⟨c4184M,
  GhostNGram.check_neverHalts c4184M c4184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4184t_closed)⟩
noncomputable def c4185M : Machine 4 := unpackMachine4 2229443397
noncomputable def c4185tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330c0fc33f0c0300f000c3030ccc30f0
noncomputable def c4185tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13307cc10f073ccc330cccf3300c1
noncomputable def c4185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c4185tll c4185tlr
noncomputable def c4185trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f0cc3333ccff3e0cc833e3cf8c33
noncomputable def c4185trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0ff3ccff3ffcc30f
noncomputable def c4185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c4185trl c4185trr
noncomputable def c4185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c4185tl c4185tr
noncomputable def c4185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4185t⟩
theorem c4185tll_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185tll.values = true := by
  decide +kernel
theorem c4185tlr_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185tlr.values = true := by
  decide +kernel
theorem c4185tl_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c4185tll c4185tlr (by decide +kernel) c4185tll_closed c4185tlr_closed
theorem c4185trl_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185trl.values = true := by
  decide +kernel
theorem c4185trr_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185trr.values = true := by
  decide +kernel
theorem c4185tr_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c4185trl c4185trr (by decide +kernel) c4185trl_closed c4185trr_closed
theorem c4185t_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c4185tl c4185tr (by decide +kernel) c4185tl_closed c4185tr_closed
noncomputable def c4185 : VerifiedNonhalting4 := ⟨c4185M,
  GhostNGram.check_neverHalts c4185M c4185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4185t_closed)⟩
noncomputable def c4186M : Machine 4 := unpackMachine4 2229443477
noncomputable def c4186t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f00cc8333e0c3cc00c1000c3c030033f0f0c1
noncomputable def c4186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c4186t⟩
theorem c4186t_closed : every (GhostNGram.checkLocal c4186M c4186S 2) c4186t.values = true := by
  decide +kernel
noncomputable def c4186 : VerifiedNonhalting4 := ⟨c4186M,
  GhostNGram.check_neverHalts c4186M c4186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4186t_closed)⟩
noncomputable def c4187M : Machine 4 := unpackMachine4 2229443497
noncomputable def c4187tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x643820000f190e080798003e310000000c80400071e3201002a01c79840000f9ba9c3cd838f2ef0000478f18000000000600f360000180bcd8000163015c00038f0
noncomputable def c4187tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a01f31be6cb80719f3000e000e64c003f1e399365e6000d91e6c5800048301e6000183d6948000483000038f1f59294800048362d2000120c079c78f60f
noncomputable def c4187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940035534) c4187tl c4187tr
noncomputable def c4187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x38f003e00718f1fc78c0018000), (unpackWindows 12 3 5 0x9b2e005597980f3bcd879b26c5b1695a5294a40038000), c4187t⟩
theorem c4187tl_closed : every (GhostNGram.checkLocal c4187M c4187S 2) c4187tl.values = true := by
  decide +kernel
theorem c4187tr_closed : every (GhostNGram.checkLocal c4187M c4187S 2) c4187tr.values = true := by
  decide +kernel
theorem c4187t_closed : every (GhostNGram.checkLocal c4187M c4187S 2) c4187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940035534) c4187tl c4187tr (by decide +kernel) c4187tl_closed c4187tr_closed
noncomputable def c4187 : VerifiedNonhalting4 := ⟨c4187M,
  GhostNGram.check_neverHalts c4187M c4187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4187t_closed)⟩
noncomputable def c4188M : Machine 4 := unpackMachine4 2229443557
noncomputable def c4188tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf3cff0f00f3ccf0000c3c030f03c3c3f0
noncomputable def c4188tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f30400c13c307c3fcf03f00cfcf33f3cffc
noncomputable def c4188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249660) c4188tll c4188tlr
noncomputable def c4188trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cc3f3e0c3cc0f323cf04ffc100cc8333e
noncomputable def c4188trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cfccf3cf3cff0f0ffccf00f3cc3cf0cf
noncomputable def c4188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c4188trl c4188trr
noncomputable def c4188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c4188tl c4188tr
noncomputable def c4188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4188t⟩
theorem c4188tll_closed : every (GhostNGram.checkLocal c4188M c4188S 2) c4188tll.values = true := by
  decide +kernel
theorem c4188tlr_closed : every (GhostNGram.checkLocal c4188M c4188S 2) c4188tlr.values = true := by
  decide +kernel
theorem c4188tl_closed : every (GhostNGram.checkLocal c4188M c4188S 2) c4188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249660) c4188tll c4188tlr (by decide +kernel) c4188tll_closed c4188tlr_closed
theorem c4188trl_closed : every (GhostNGram.checkLocal c4188M c4188S 2) c4188trl.values = true := by
  decide +kernel
theorem c4188trr_closed : every (GhostNGram.checkLocal c4188M c4188S 2) c4188trr.values = true := by
  decide +kernel
theorem c4188tr_closed : every (GhostNGram.checkLocal c4188M c4188S 2) c4188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c4188trl c4188trr (by decide +kernel) c4188trl_closed c4188trr_closed
theorem c4188t_closed : every (GhostNGram.checkLocal c4188M c4188S 2) c4188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c4188tl c4188tr (by decide +kernel) c4188tl_closed c4188tr_closed
noncomputable def c4188 : VerifiedNonhalting4 := ⟨c4188M,
  GhostNGram.check_neverHalts c4188M c4188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4188t_closed)⟩
noncomputable def c4189M : Machine 4 := unpackMachine4 2229443577
noncomputable def c4189tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f0c0f333c03c30f000c3030ccc03f0
noncomputable def c4189tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf040c13307cc1cff0ffc33f3cfc0ff3ffc
noncomputable def c4189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c4189tll c4189tlr
noncomputable def c4189trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfbff20cf8f3ef3c83f2ff0433233c8ff2
noncomputable def c4189trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3fcfc0f3ffbffe33cff0f
noncomputable def c4189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c4189trl c4189trr
noncomputable def c4189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c4189tl c4189tr
noncomputable def c4189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4189t⟩
theorem c4189tll_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189tll.values = true := by
  decide +kernel
theorem c4189tlr_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189tlr.values = true := by
  decide +kernel
theorem c4189tl_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c4189tll c4189tlr (by decide +kernel) c4189tll_closed c4189tlr_closed
theorem c4189trl_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189trl.values = true := by
  decide +kernel
theorem c4189trr_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189trr.values = true := by
  decide +kernel
theorem c4189tr_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c4189trl c4189trr (by decide +kernel) c4189trl_closed c4189trr_closed
theorem c4189t_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c4189tl c4189tr (by decide +kernel) c4189tl_closed c4189tr_closed
noncomputable def c4189 : VerifiedNonhalting4 := ⟨c4189M,
  GhostNGram.check_neverHalts c4189M c4189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4189t_closed)⟩
noncomputable def c4190M : Machine 4 := unpackMachine4 2229443597
noncomputable def c4190tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccfc303cccf00f000c3030ccc30f0
noncomputable def c4190tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04cc1f3073fc33f3cfc0ff00c1
noncomputable def c4190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c4190tll c4190tlr
noncomputable def c4190trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccf3f3ccf3eff043320cfbf3e
noncomputable def c4190trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccfffcfc0ffc3fccf
noncomputable def c4190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c4190trl c4190trr
noncomputable def c4190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c4190tl c4190tr
noncomputable def c4190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4190t⟩
theorem c4190tll_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190tll.values = true := by
  decide +kernel
theorem c4190tlr_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190tlr.values = true := by
  decide +kernel
theorem c4190tl_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c4190tll c4190tlr (by decide +kernel) c4190tll_closed c4190tlr_closed
theorem c4190trl_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190trl.values = true := by
  decide +kernel
theorem c4190trr_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190trr.values = true := by
  decide +kernel
theorem c4190tr_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c4190trl c4190trr (by decide +kernel) c4190trl_closed c4190trr_closed
theorem c4190t_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c4190tl c4190tr (by decide +kernel) c4190tl_closed c4190tr_closed
noncomputable def c4190 : VerifiedNonhalting4 := ⟨c4190M,
  GhostNGram.check_neverHalts c4190M c4190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4190t_closed)⟩
noncomputable def c4191M : Machine 4 := unpackMachine4 2232659217
noncomputable def c4191t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c03320ccf830f33c304030d000c3c030003040ccd
noncomputable def c4191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c4191t⟩
theorem c4191t_closed : every (GhostNGram.checkLocal c4191M c4191S 2) c4191t.values = true := by
  decide +kernel
noncomputable def c4191 : VerifiedNonhalting4 := ⟨c4191M,
  GhostNGram.check_neverHalts c4191M c4191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4191t_closed)⟩
noncomputable def c4192M : Machine 4 := unpackMachine4 2232667217
noncomputable def c4192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c13ff0400c13c3040cc1f33c3c3f0000c3c030f03c3cff0
noncomputable def c4192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3c3cf33c03cf30f03cf83f3e00cc8033e0ccf830f3
noncomputable def c4192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c4192tl c4192tr
noncomputable def c4192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4192t⟩
theorem c4192tl_closed : every (GhostNGram.checkLocal c4192M c4192S 2) c4192tl.values = true := by
  decide +kernel
theorem c4192tr_closed : every (GhostNGram.checkLocal c4192M c4192S 2) c4192tr.values = true := by
  decide +kernel
theorem c4192t_closed : every (GhostNGram.checkLocal c4192M c4192S 2) c4192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c4192tl c4192tr (by decide +kernel) c4192tl_closed c4192tr_closed
noncomputable def c4192 : VerifiedNonhalting4 := ⟨c4192M,
  GhostNGram.check_neverHalts c4192M c4192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4192t_closed)⟩
noncomputable def c4193M : Machine 4 := unpackMachine4 2232691217
noncomputable def c4193tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3307cff000304f0c1f03c3ccf0000c3c03000cc3c3f0
noncomputable def c4193tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3c3cf33c03cf30f0ccf83f3e3ff040ccd00cc830f3
noncomputable def c4193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c4193tl c4193tr
noncomputable def c4193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4193t⟩
theorem c4193tl_closed : every (GhostNGram.checkLocal c4193M c4193S 2) c4193tl.values = true := by
  decide +kernel
theorem c4193tr_closed : every (GhostNGram.checkLocal c4193M c4193S 2) c4193tr.values = true := by
  decide +kernel
theorem c4193t_closed : every (GhostNGram.checkLocal c4193M c4193S 2) c4193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c4193tl c4193tr (by decide +kernel) c4193tl_closed c4193tr_closed
noncomputable def c4193 : VerifiedNonhalting4 := ⟨c4193M,
  GhostNGram.check_neverHalts c4193M c4193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4193t_closed)⟩
noncomputable def c4194M : Machine 4 := unpackMachine4 2232699217
noncomputable def c4194tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ef92d6b5e00000000c805af90d6b5e07be435ad781af92d6b5e07be4000d781af9006b5e000000000600ed400001806be4000d781ef9006b5e0
noncomputable def c4194tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e2f4a35000ebc5e8d40768003c21000f4a528d4003de94a3500017a5207400062f481d00017a4080400062f020100014a520740000f1781d
noncomputable def c4194tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86573569) c4194tlll c4194tllr
noncomputable def c4194tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1af7e2f4a3d7bdf8bd28f5ef7de94a3d01db8bd28f4ed7e2f4a3d01db7a528f4ed7de94a3d3b5f4a528f5af7d294a3d7bdf4a528f5af7de94a3d
noncomputable def c4194tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xed7ad6bc496bdeb5af124ed78d6bc496bde35af125ef78d6bc493b5e01af125af7806bc493b5ebc5e8f5af7af17a3d7bdebc5e8f5ef7806bc49
noncomputable def c4194tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31858981437) c4194tlrl c4194tlrr
noncomputable def c4194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31896193597) c4194tll c4194tlr
noncomputable def c4194trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xed7ad78bbe6bdeb5e2ef9af78d78bbe7bde35e2ef8076ad78bbe000e01e2ed80768d78bbe00000190e08000520438200017810e08ed78d78bbe
noncomputable def c4194trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x76af177c33b5f4a51f4c076de947c301db8bd1f0c0768f177c3000f7a41a4c003e2f069301da000103c0038003693000f4a41a4c076d2947c3
noncomputable def c4194trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128069757886) c4194trll c4194trlr
noncomputable def c4194trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ef78f177d33b5ebc5df4def7e2f47d33b5e3c5df4daf78f177d37bdf7a51f4ced7e2f47d37bdf4a51f4ced7de947d36bdf7a51f4daf7e2f47d3
noncomputable def c4194trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7bdeb5e257def78d7895f3b5eb5e257daf7ad7895f7bde01e257ced78d7895f7bdebc5df4ced7807895f6bde01e257daf78d7895f
noncomputable def c4194trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853193549779) c4194trrl c4194trrr
noncomputable def c4194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853230761939) c4194trl c4194trr
noncomputable def c4194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128069704777) c4194tl c4194tr
noncomputable def c4194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x5af035e003c2f171e2f8bd2f4a5294c5e17a429482d6b1ad601ac0018000), (unpackWindows 6 3 5 0x1ef7b5ef3b5e03b40038000), c4194t⟩
theorem c4194tlll_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194tlll.values = true := by
  decide +kernel
theorem c4194tllr_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194tllr.values = true := by
  decide +kernel
theorem c4194tll_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86573569) c4194tlll c4194tllr (by decide +kernel) c4194tlll_closed c4194tllr_closed
theorem c4194tlrl_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194tlrl.values = true := by
  decide +kernel
theorem c4194tlrr_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194tlrr.values = true := by
  decide +kernel
theorem c4194tlr_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31858981437) c4194tlrl c4194tlrr (by decide +kernel) c4194tlrl_closed c4194tlrr_closed
theorem c4194tl_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31896193597) c4194tll c4194tlr (by decide +kernel) c4194tll_closed c4194tlr_closed
theorem c4194trll_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194trll.values = true := by
  decide +kernel
theorem c4194trlr_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194trlr.values = true := by
  decide +kernel
theorem c4194trl_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128069757886) c4194trll c4194trlr (by decide +kernel) c4194trll_closed c4194trlr_closed
theorem c4194trrl_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194trrl.values = true := by
  decide +kernel
theorem c4194trrr_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194trrr.values = true := by
  decide +kernel
theorem c4194trr_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853193549779) c4194trrl c4194trrr (by decide +kernel) c4194trrl_closed c4194trrr_closed
theorem c4194tr_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853230761939) c4194trl c4194trr (by decide +kernel) c4194trl_closed c4194trr_closed
theorem c4194t_closed : every (GhostNGram.checkLocal c4194M c4194S 2) c4194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128069704777) c4194tl c4194tr (by decide +kernel) c4194tl_closed c4194tr_closed
noncomputable def c4194 : VerifiedNonhalting4 := ⟨c4194M,
  GhostNGram.check_neverHalts c4194M c4194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4194t_closed)⟩
noncomputable def c4195M : Machine 4 := unpackMachine4 2232707217
noncomputable def c4195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c1f3fc000c13c307ccf0000c3c030f03c3c3f0
noncomputable def c4195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f0f3ccf00f3cc3c3f3e0333403320ccf830f3
noncomputable def c4195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c4195tl c4195tr
noncomputable def c4195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4195t⟩
theorem c4195tl_closed : every (GhostNGram.checkLocal c4195M c4195S 2) c4195tl.values = true := by
  decide +kernel
theorem c4195tr_closed : every (GhostNGram.checkLocal c4195M c4195S 2) c4195tr.values = true := by
  decide +kernel
theorem c4195t_closed : every (GhostNGram.checkLocal c4195M c4195S 2) c4195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c4195tl c4195tr (by decide +kernel) c4195tl_closed c4195tr_closed
noncomputable def c4195 : VerifiedNonhalting4 := ⟨c4195M,
  GhostNGram.check_neverHalts c4195M c4195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4195t_closed)⟩
noncomputable def c4196M : Machine 4 := unpackMachine4 2232715217
noncomputable def c4196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff0400c13c304f3c1f33c3c3f0000c3c030f03c3cff0
noncomputable def c4196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f0f3ccf00f3cc3c033300cc8333e0fcf830f3
noncomputable def c4196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c4196tl c4196tr
noncomputable def c4196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4196t⟩
theorem c4196tl_closed : every (GhostNGram.checkLocal c4196M c4196S 2) c4196tl.values = true := by
  decide +kernel
theorem c4196tr_closed : every (GhostNGram.checkLocal c4196M c4196S 2) c4196tr.values = true := by
  decide +kernel
theorem c4196t_closed : every (GhostNGram.checkLocal c4196M c4196S 2) c4196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c4196tl c4196tr (by decide +kernel) c4196tl_closed c4196tr_closed
noncomputable def c4196 : VerifiedNonhalting4 := ⟨c4196M,
  GhostNGram.check_neverHalts c4196M c4196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4196t_closed)⟩
noncomputable def c4197M : Machine 4 := unpackMachine4 2232739217
noncomputable def c4197t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03c03320ccf830f33c304333d000c3c030003040cfd
noncomputable def c4197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c4197t⟩
theorem c4197t_closed : every (GhostNGram.checkLocal c4197M c4197S 2) c4197t.values = true := by
  decide +kernel
noncomputable def c4197 : VerifiedNonhalting4 := ⟨c4197M,
  GhostNGram.check_neverHalts c4197M c4197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4197t_closed)⟩
noncomputable def c4198M : Machine 4 := unpackMachine4 2232747217
noncomputable def c4198t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f00cc8333e0c3ccf0c1000c3c030003040cfd
noncomputable def c4198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c4198t⟩
theorem c4198t_closed : every (GhostNGram.checkLocal c4198M c4198S 2) c4198t.values = true := by
  decide +kernel
noncomputable def c4198 : VerifiedNonhalting4 := ⟨c4198M,
  GhostNGram.check_neverHalts c4198M c4198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4198t_closed)⟩
noncomputable def c4199M : Machine 4 := unpackMachine4 2232755217
noncomputable def c4199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330433c100304cff0f3fc0f0c130fc0ccf0f33c0c0f0000c3c030f03c3c3f0
noncomputable def c4199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cff0f0cc3c3cf33c03cf30f0fcf8333e03cf80cfd0ff04ffc100cc830f3
noncomputable def c4199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c4199tl c4199tr
noncomputable def c4199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4199t⟩
theorem c4199tl_closed : every (GhostNGram.checkLocal c4199M c4199S 2) c4199tl.values = true := by
  decide +kernel
theorem c4199tr_closed : every (GhostNGram.checkLocal c4199M c4199S 2) c4199tr.values = true := by
  decide +kernel
theorem c4199t_closed : every (GhostNGram.checkLocal c4199M c4199S 2) c4199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c4199tl c4199tr (by decide +kernel) c4199tl_closed c4199tr_closed
noncomputable def c4199 : VerifiedNonhalting4 := ⟨c4199M,
  GhostNGram.check_neverHalts c4199M c4199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4199t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
