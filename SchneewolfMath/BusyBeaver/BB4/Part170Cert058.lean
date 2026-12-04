import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c4148M : Machine 4 := unpackMachine4 22988893277
noncomputable def c4148tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf13f33fcc00c0cccf3300f1
noncomputable def c4148tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338c0ef03b0ce3ff7ffdffc43fdcff700e
noncomputable def c4148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4148tll c4148tlr
noncomputable def c4148trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0f333cfcf300cf033cf38fceff380f3
noncomputable def c4148trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc0fc0ff3fcfff300ff0ff
noncomputable def c4148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c4148trl c4148trr
noncomputable def c4148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c4148tl c4148tr
noncomputable def c4148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4148t⟩
theorem c4148tll_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tll.values = true := by
  decide +kernel
theorem c4148tlr_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tlr.values = true := by
  decide +kernel
theorem c4148tl_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4148tll c4148tlr (by decide +kernel) c4148tll_closed c4148tlr_closed
theorem c4148trl_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148trl.values = true := by
  decide +kernel
theorem c4148trr_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148trr.values = true := by
  decide +kernel
theorem c4148tr_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c4148trl c4148trr (by decide +kernel) c4148trl_closed c4148trr_closed
theorem c4148t_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c4148tl c4148tr (by decide +kernel) c4148tl_closed c4148tr_closed
noncomputable def c4148 : VerifiedNonhalting4 := ⟨c4148M,
  GhostNGram.check_neverHalts c4148M c4148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4148t_closed)⟩
noncomputable def c4149M : Machine 4 := unpackMachine4 22988893477
noncomputable def c4149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdffc43f13fc43fd33c7ffc03c7cfc00c0cfc3ff3cf1
noncomputable def c4149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0fff03fc3ff3ff33cffcec0cfccef038cce3f3bcf3
noncomputable def c4149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4149tl c4149tr
noncomputable def c4149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4149t⟩
theorem c4149tl_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149tl.values = true := by
  decide +kernel
theorem c4149tr_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149tr.values = true := by
  decide +kernel
theorem c4149t_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4149tl c4149tr (by decide +kernel) c4149tl_closed c4149tr_closed
noncomputable def c4149 : VerifiedNonhalting4 := ⟨c4149M,
  GhostNGram.check_neverHalts c4149M c4149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4149t_closed)⟩
noncomputable def c4150M : Machine 4 := unpackMachine4 22989061217
noncomputable def c4150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd0ff4ffd33f7ff1f0f7cfd0fc4cf1f3c7c3100c303003c4ff1
noncomputable def c4150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ffcf3c0fc3ffc0ccfceff38cce303bc0ef338cf3
noncomputable def c4150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c4150tl c4150tr
noncomputable def c4150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4150t⟩
theorem c4150tl_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150tl.values = true := by
  decide +kernel
theorem c4150tr_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150tr.values = true := by
  decide +kernel
theorem c4150t_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c4150tl c4150tr (by decide +kernel) c4150tl_closed c4150tr_closed
noncomputable def c4150 : VerifiedNonhalting4 := ⟨c4150M,
  GhostNGram.check_neverHalts c4150M c4150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4150t_closed)⟩
noncomputable def c4151M : Machine 4 := unpackMachine4 22990661217
noncomputable def c4151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffd0ff4ffd33f7ff1f0f7cfd0fc4cf1f3c7c3100c3c3003c4ff1
noncomputable def c4151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ffcf3c0fc3ffc0ccfceff38cce303bc0ef338cf3
noncomputable def c4151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4151tl c4151tr
noncomputable def c4151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4151t⟩
theorem c4151tl_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151tl.values = true := by
  decide +kernel
theorem c4151tr_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151tr.values = true := by
  decide +kernel
theorem c4151t_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4151tl c4151tr (by decide +kernel) c4151tl_closed c4151tr_closed
noncomputable def c4151 : VerifiedNonhalting4 := ⟨c4151M,
  GhostNGram.check_neverHalts c4151M c4151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4151t_closed)⟩
noncomputable def c4152M : Machine 4 := unpackMachine4 22988949217
noncomputable def c4152tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x9ce733d5f19b1002733d5f19b104e733d5f19b1000003d5f19b1000000000018000000000032810000001eaf281000133d5f19b1
noncomputable def c4152tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x5000f79e104e73000179e19ce73000179e19ce7301eaf5cd0001301eaf5cd0027301eaf5cd04e7301eaf5cd000b3000179e1
noncomputable def c4152tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21507012045) c4152tlll c4152tllr
noncomputable def c4152tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x2733d5eb64e000003d5eb64e000133d5eb64e04e7301eafc460001301eafc460027301eafc469ce7301eafc46000003d5eb6169ce7301ebb9e1000050000040e0027301ebb9e104e73000f79e19ce73000f79e10001301ebb9e104e7301ebb9e100005000f5c3e
noncomputable def c4152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2692945508833) c4152tll c4152tlr
noncomputable def c4152trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x500007aa30167800000b9f9ce7800000b9f9ce7800000383000a8000003832ce780000038300000000f579704e73000f5c6e9ce7300007c5e00273000f5c6e000b300007c5e9ce733d5eb64e0167300000c5e9ce7300000c5e04e7300007c5e9ce73000f5c6e
noncomputable def c4152trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x9ce7300007ae30167300007ae304e7300007ae304e7800007bd79ce73000f57cf000b800007bd79ce7800007bd700273000f57cf9ce78000f5dbf000b3000f57cf00278000f5dbf0026c01eaf8af04e6c01eaf8af9ce6c01eaf8af04e78000f5dbf04e73000f57cf
noncomputable def c4152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 51571783855) c4152trl c4152trr
noncomputable def c4152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 86256857822798) c4152tl c4152tr
noncomputable def c4152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0xf501eaf0000700000), (unpackWindows 8 4 5 0x9ce7304e730167300273000b3000130000500000), c4152t⟩
theorem c4152tlll_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152tlll.values = true := by
  decide +kernel
theorem c4152tllr_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152tllr.values = true := by
  decide +kernel
theorem c4152tll_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21507012045) c4152tlll c4152tllr (by decide +kernel) c4152tlll_closed c4152tllr_closed
theorem c4152tlr_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152tlr.values = true := by
  decide +kernel
theorem c4152tl_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2692945508833) c4152tll c4152tlr (by decide +kernel) c4152tll_closed c4152tlr_closed
theorem c4152trl_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152trl.values = true := by
  decide +kernel
theorem c4152trr_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152trr.values = true := by
  decide +kernel
theorem c4152tr_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 51571783855) c4152trl c4152trr (by decide +kernel) c4152trl_closed c4152trr_closed
theorem c4152t_closed : every (GhostNGram.checkLocal c4152M c4152S 3) c4152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 86256857822798) c4152tl c4152tr (by decide +kernel) c4152tl_closed c4152tr_closed
noncomputable def c4152 : VerifiedNonhalting4 := ⟨c4152M,
  GhostNGram.check_neverHalts c4152M c4152S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4152t_closed)⟩
noncomputable def c4153M : Machine 4 := unpackMachine4 24268965337
noncomputable def c4153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcfccff3c3cf033cccccf330380f10f080cc00c03300f30f0e
noncomputable def c4153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4153t⟩
theorem c4153t_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153t.values = true := by
  decide +kernel
noncomputable def c4153 : VerifiedNonhalting4 := ⟨c4153M,
  GhostNGram.check_neverHalts c4153M c4153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4153t_closed)⟩
noncomputable def c4154M : Machine 4 := unpackMachine4 24269173217
noncomputable def c4154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcfccff3c3cf033cccccf330383cd0f080f100c03300334f0e
noncomputable def c4154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4154t⟩
theorem c4154t_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154t.values = true := by
  decide +kernel
noncomputable def c4154 : VerifiedNonhalting4 := ⟨c4154M,
  GhostNGram.check_neverHalts c4154M c4154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4154t_closed)⟩
noncomputable def c4155M : Machine 4 := unpackMachine4 24269253217
noncomputable def c4155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff703d03f70fd3fc00f100c0cf00fc03f1
noncomputable def c4155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffccf3c0ff0ff3338fce0f08fc2303b033
noncomputable def c4155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c4155tl c4155tr
noncomputable def c4155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4155t⟩
theorem c4155tl_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155tl.values = true := by
  decide +kernel
theorem c4155tr_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155tr.values = true := by
  decide +kernel
theorem c4155t_closed : every (GhostNGram.checkLocal c4155M c4155S 1) c4155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c4155tl c4155tr (by decide +kernel) c4155tl_closed c4155tr_closed
noncomputable def c4155 : VerifiedNonhalting4 := ⟨c4155M,
  GhostNGram.check_neverHalts c4155M c4155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4155t_closed)⟩
noncomputable def c4156M : Machine 4 := unpackMachine4 24269765217
noncomputable def c4156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30ffccf3cccf0f3cfccc0e3c380f100c03300f0b033
noncomputable def c4156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4156t⟩
theorem c4156t_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156t.values = true := by
  decide +kernel
noncomputable def c4156 : VerifiedNonhalting4 := ⟨c4156M,
  GhostNGram.check_neverHalts c4156M c4156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4156t_closed)⟩
noncomputable def c4157M : Machine 4 := unpackMachine4 24269973217
noncomputable def c4157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff3f33fcf0f3c0cf33333ccc0e0f08fc20c340300cc40f13308f0e
noncomputable def c4157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4157t⟩
theorem c4157t_closed : every (GhostNGram.checkLocal c4157M c4157S 1) c4157t.values = true := by
  decide +kernel
noncomputable def c4157 : VerifiedNonhalting4 := ⟨c4157M,
  GhostNGram.check_neverHalts c4157M c4157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4157t_closed)⟩
noncomputable def c4158M : Machine 4 := unpackMachine4 24270053217
noncomputable def c4158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce0f08fc230383f10cf433100c00f003c4cc2
noncomputable def c4158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c4158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4158tl c4158tr
noncomputable def c4158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4158t⟩
theorem c4158tl_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158tl.values = true := by
  decide +kernel
theorem c4158tr_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158tr.values = true := by
  decide +kernel
theorem c4158t_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4158tl c4158tr (by decide +kernel) c4158tl_closed c4158tr_closed
noncomputable def c4158 : VerifiedNonhalting4 := ⟨c4158M,
  GhostNGram.check_neverHalts c4158M c4158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4158t_closed)⟩
noncomputable def c4159M : Machine 4 := unpackMachine4 24270565337
noncomputable def c4159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcfccff3c3cf033cccccf330380f10fc8ccc00c030c3f30f0e
noncomputable def c4159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4159t⟩
theorem c4159t_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159t.values = true := by
  decide +kernel
noncomputable def c4159 : VerifiedNonhalting4 := ⟨c4159M,
  GhostNGram.check_neverHalts c4159M c4159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4159t_closed)⟩
noncomputable def c4160M : Machine 4 := unpackMachine4 24270565537
noncomputable def c4160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133c8ffcfff00f133f3cfc00c03f0f0f03fc
noncomputable def c4160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ff3f3b0333fc8c0e3338cf3
noncomputable def c4160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4160tl c4160tr
noncomputable def c4160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4160t⟩
theorem c4160tl_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tl.values = true := by
  decide +kernel
theorem c4160tr_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160tr.values = true := by
  decide +kernel
theorem c4160t_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4160tl c4160tr (by decide +kernel) c4160tl_closed c4160tr_closed
noncomputable def c4160 : VerifiedNonhalting4 := ⟨c4160M,
  GhostNGram.check_neverHalts c4160M c4160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4160t_closed)⟩
noncomputable def c4161M : Machine 4 := unpackMachine4 24271365237
noncomputable def c4161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c43f133c80cc00c03f000303cc
noncomputable def c4161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0333038cce3f38cf3
noncomputable def c4161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4161tl c4161tr
noncomputable def c4161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4161t⟩
theorem c4161tl_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161tl.values = true := by
  decide +kernel
theorem c4161tr_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161tr.values = true := by
  decide +kernel
theorem c4161t_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4161tl c4161tr (by decide +kernel) c4161tl_closed c4161tr_closed
noncomputable def c4161 : VerifiedNonhalting4 := ⟨c4161M,
  GhostNGram.check_neverHalts c4161M c4161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4161t_closed)⟩
noncomputable def c4162M : Machine 4 := unpackMachine4 24271365277
noncomputable def c4162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0338cf20fc8ff203c43f100c03f00f300f2
noncomputable def c4162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff33cc03f0f38fcec0cf03f
noncomputable def c4162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4162tl c4162tr
noncomputable def c4162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4162t⟩
theorem c4162tl_closed : every (GhostNGram.checkLocal c4162M c4162S 1) c4162tl.values = true := by
  decide +kernel
theorem c4162tr_closed : every (GhostNGram.checkLocal c4162M c4162S 1) c4162tr.values = true := by
  decide +kernel
theorem c4162t_closed : every (GhostNGram.checkLocal c4162M c4162S 1) c4162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4162tl c4162tr (by decide +kernel) c4162tl_closed c4162tr_closed
noncomputable def c4162 : VerifiedNonhalting4 := ⟨c4162M,
  GhostNGram.check_neverHalts c4162M c4162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4162t_closed)⟩
noncomputable def c4163M : Machine 4 := unpackMachine4 24271365297
noncomputable def c4163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e33c83f23fc80f100c03f00f303f1
noncomputable def c4163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f3f3b03333cc0ff
noncomputable def c4163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4163tl c4163tr
noncomputable def c4163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4163t⟩
theorem c4163tl_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163tl.values = true := by
  decide +kernel
theorem c4163tr_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163tr.values = true := by
  decide +kernel
theorem c4163t_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4163tl c4163tr (by decide +kernel) c4163tl_closed c4163tr_closed
noncomputable def c4163 : VerifiedNonhalting4 := ⟨c4163M,
  GhostNGram.check_neverHalts c4163M c4163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4163t_closed)⟩
noncomputable def c4164M : Machine 4 := unpackMachine4 24271365337
noncomputable def c4164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce0fc8ff230380f10fc43f000c03300f30cf2
noncomputable def c4164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c4164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4164tl c4164tr
noncomputable def c4164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4164t⟩
theorem c4164tl_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164tl.values = true := by
  decide +kernel
theorem c4164tr_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164tr.values = true := by
  decide +kernel
theorem c4164t_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4164tl c4164tr (by decide +kernel) c4164tl_closed c4164tr_closed
noncomputable def c4164 : VerifiedNonhalting4 := ⟨c4164M,
  GhostNGram.check_neverHalts c4164M c4164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4164t_closed)⟩
noncomputable def c4165M : Machine 4 := unpackMachine4 24271365357
noncomputable def c4165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20fc4cf20fc833100c03f00f300f1
noncomputable def c4165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4165tl c4165tr
noncomputable def c4165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4165t⟩
theorem c4165tl_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165tl.values = true := by
  decide +kernel
theorem c4165tr_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165tr.values = true := by
  decide +kernel
theorem c4165t_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4165tl c4165tr (by decide +kernel) c4165tl_closed c4165tr_closed
noncomputable def c4165 : VerifiedNonhalting4 := ⟨c4165M,
  GhostNGram.check_neverHalts c4165M c4165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4165t_closed)⟩
noncomputable def c4166M : Machine 4 := unpackMachine4 24271365377
noncomputable def c4166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e33c83f23fc80f10fc43f000c00f00f30332
noncomputable def c4166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3fccf3cfcf3333f3b033c3ccff3
noncomputable def c4166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4166tl c4166tr
noncomputable def c4166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4166t⟩
theorem c4166tl_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166tl.values = true := by
  decide +kernel
theorem c4166tr_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166tr.values = true := by
  decide +kernel
theorem c4166t_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4166tl c4166tr (by decide +kernel) c4166tl_closed c4166tr_closed
noncomputable def c4166 : VerifiedNonhalting4 := ⟨c4166M,
  GhostNGram.check_neverHalts c4166M c4166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4166t_closed)⟩
noncomputable def c4167M : Machine 4 := unpackMachine4 24271365397
noncomputable def c4167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcec0ccf0e3fc8c0e33383f133c83cc00c03f003c43f2
noncomputable def c4167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3fc3f3cfcf0f3cccc0f333ccff3
noncomputable def c4167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c4167tl c4167tr
noncomputable def c4167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4167t⟩
theorem c4167tl_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167tl.values = true := by
  decide +kernel
theorem c4167tr_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167tr.values = true := by
  decide +kernel
theorem c4167t_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c4167tl c4167tr (by decide +kernel) c4167tl_closed c4167tr_closed
noncomputable def c4167 : VerifiedNonhalting4 := ⟨c4167M,
  GhostNGram.check_neverHalts c4167M c4167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4167t_closed)⟩
noncomputable def c4168M : Machine 4 := unpackMachine4 24271365477
noncomputable def c4168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc80f100c03f00ff03f1
noncomputable def c4168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4168tl c4168tr
noncomputable def c4168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4168t⟩
theorem c4168tl_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168tl.values = true := by
  decide +kernel
theorem c4168tr_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168tr.values = true := by
  decide +kernel
theorem c4168t_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4168tl c4168tr (by decide +kernel) c4168tl_closed c4168tr_closed
noncomputable def c4168 : VerifiedNonhalting4 := ⟨c4168M,
  GhostNGram.check_neverHalts c4168M c4168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4168t_closed)⟩
noncomputable def c4169M : Machine 4 := unpackMachine4 24271365497
noncomputable def c4169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33383f23fc8c0e03c43f100c03f00ff0cf2
noncomputable def c4169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccff0fff3ffc0fc0ff3f3b03333cf0ff
noncomputable def c4169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c4169tl c4169tr
noncomputable def c4169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4169t⟩
theorem c4169tl_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169tl.values = true := by
  decide +kernel
theorem c4169tr_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169tr.values = true := by
  decide +kernel
theorem c4169t_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c4169tl c4169tr (by decide +kernel) c4169tl_closed c4169tr_closed
noncomputable def c4169 : VerifiedNonhalting4 := ⟨c4169M,
  GhostNGram.check_neverHalts c4169M c4169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4169t_closed)⟩
noncomputable def c4170M : Machine 4 := unpackMachine4 24271365537
noncomputable def c4170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc80f100c03f00ff03f1
noncomputable def c4170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4170tl c4170tr
noncomputable def c4170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4170t⟩
theorem c4170tl_closed : every (GhostNGram.checkLocal c4170M c4170S 1) c4170tl.values = true := by
  decide +kernel
theorem c4170tr_closed : every (GhostNGram.checkLocal c4170M c4170S 1) c4170tr.values = true := by
  decide +kernel
theorem c4170t_closed : every (GhostNGram.checkLocal c4170M c4170S 1) c4170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4170tl c4170tr (by decide +kernel) c4170tl_closed c4170tr_closed
noncomputable def c4170 : VerifiedNonhalting4 := ⟨c4170M,
  GhostNGram.check_neverHalts c4170M c4170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4170t_closed)⟩
noncomputable def c4171M : Machine 4 := unpackMachine4 24271365557
noncomputable def c4171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc80f100c03f00ff03f1
noncomputable def c4171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4171tl c4171tr
noncomputable def c4171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4171t⟩
theorem c4171tl_closed : every (GhostNGram.checkLocal c4171M c4171S 1) c4171tl.values = true := by
  decide +kernel
theorem c4171tr_closed : every (GhostNGram.checkLocal c4171M c4171S 1) c4171tr.values = true := by
  decide +kernel
theorem c4171t_closed : every (GhostNGram.checkLocal c4171M c4171S 1) c4171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4171tl c4171tr (by decide +kernel) c4171tl_closed c4171tr_closed
noncomputable def c4171 : VerifiedNonhalting4 := ⟨c4171M,
  GhostNGram.check_neverHalts c4171M c4171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4171t_closed)⟩
noncomputable def c4172M : Machine 4 := unpackMachine4 24271365577
noncomputable def c4172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc80f100c03f00ff03f1
noncomputable def c4172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4172tl c4172tr
noncomputable def c4172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4172t⟩
theorem c4172tl_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tl.values = true := by
  decide +kernel
theorem c4172tr_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tr.values = true := by
  decide +kernel
theorem c4172t_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4172tl c4172tr (by decide +kernel) c4172tl_closed c4172tr_closed
noncomputable def c4172 : VerifiedNonhalting4 := ⟨c4172M,
  GhostNGram.check_neverHalts c4172M c4172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4172t_closed)⟩
noncomputable def c4173M : Machine 4 := unpackMachine4 24271365597
noncomputable def c4173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e33c83f23fc80f100c03f00ff03f1
noncomputable def c4173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc3f33f3b03333cf03f
noncomputable def c4173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c4173tl c4173tr
noncomputable def c4173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4173t⟩
theorem c4173tl_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173tl.values = true := by
  decide +kernel
theorem c4173tr_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173tr.values = true := by
  decide +kernel
theorem c4173t_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c4173tl c4173tr (by decide +kernel) c4173tl_closed c4173tr_closed
noncomputable def c4173 : VerifiedNonhalting4 := ⟨c4173M,
  GhostNGram.check_neverHalts c4173M c4173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4173t_closed)⟩
noncomputable def c4174M : Machine 4 := unpackMachine4 24271573217
noncomputable def c4174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e33383f23fc8c0e0fc43cd00c033003c4cf2
noncomputable def c4174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03fccff0ff33cf3f3c0cf333c3ccff3
noncomputable def c4174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4174tl c4174tr
noncomputable def c4174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4174t⟩
theorem c4174tl_closed : every (GhostNGram.checkLocal c4174M c4174S 1) c4174tl.values = true := by
  decide +kernel
theorem c4174tr_closed : every (GhostNGram.checkLocal c4174M c4174S 1) c4174tr.values = true := by
  decide +kernel
theorem c4174t_closed : every (GhostNGram.checkLocal c4174M c4174S 1) c4174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4174tl c4174tr (by decide +kernel) c4174tl_closed c4174tr_closed
noncomputable def c4174 : VerifiedNonhalting4 := ⟨c4174M,
  GhostNGram.check_neverHalts c4174M c4174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4174t_closed)⟩
noncomputable def c4175M : Machine 4 := unpackMachine4 24271653217
noncomputable def c4175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf20fc83f100c03f003c43fd
noncomputable def c4175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c4175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4175tl c4175tr
noncomputable def c4175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4175t⟩
theorem c4175tl_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175tl.values = true := by
  decide +kernel
theorem c4175tr_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175tr.values = true := by
  decide +kernel
theorem c4175t_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4175tl c4175tr (by decide +kernel) c4175tl_closed c4175tr_closed
noncomputable def c4175 : VerifiedNonhalting4 := ⟨c4175M,
  GhostNGram.check_neverHalts c4175M c4175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4175t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
