import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1146M : Machine 4 := unpackMachine4 780651277
noncomputable def c1146tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c130333c0cc00307c0f0000c0c030303c0c00c
noncomputable def c1146tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330d0c037300d0cc34f3c1cc30433c1ccf07f3c1
noncomputable def c1146tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c1146tlll c1146tllr
noncomputable def c1146tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300323cf37f3cd000c833cdfcc3430cdcc33733cd
noncomputable def c1146tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc803f2c0fc800f2c0cc8c332f0ccb00f2
noncomputable def c1146tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1146tlrl c1146tlrr
noncomputable def c1146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c1146tll c1146tlr
noncomputable def c1146trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0e03c3b0f0e33c38c30ec0038030ec0c3bc30e
noncomputable def c1146trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccc0f3f03cc00f3cfc38ff0effc3b00f3
noncomputable def c1146trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c1146trll c1146trlr
noncomputable def c1146trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3ff3cc03f3c0fcf3cf3333cfccf30f3ccfcf3
noncomputable def c1146trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1146trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c1146trrl c1146trrr
noncomputable def c1146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1146trl c1146trr
noncomputable def c1146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c1146tl c1146tr
noncomputable def c1146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1146t⟩
theorem c1146tlll_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlll.values = true := by
  decide +kernel
theorem c1146tllr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tllr.values = true := by
  decide +kernel
theorem c1146tll_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c1146tlll c1146tllr (by decide +kernel) c1146tlll_closed c1146tllr_closed
theorem c1146tlrl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlrl.values = true := by
  decide +kernel
theorem c1146tlrr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlrr.values = true := by
  decide +kernel
theorem c1146tlr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1146tlrl c1146tlrr (by decide +kernel) c1146tlrl_closed c1146tlrr_closed
theorem c1146tl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c1146tll c1146tlr (by decide +kernel) c1146tll_closed c1146tlr_closed
theorem c1146trll_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trll.values = true := by
  decide +kernel
theorem c1146trlr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trlr.values = true := by
  decide +kernel
theorem c1146trl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c1146trll c1146trlr (by decide +kernel) c1146trll_closed c1146trlr_closed
theorem c1146trrl_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trrl.values = true := by
  decide +kernel
theorem c1146trrr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trrr.values = true := by
  decide +kernel
theorem c1146trr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c1146trrl c1146trrr (by decide +kernel) c1146trrl_closed c1146trrr_closed
theorem c1146tr_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1146trl c1146trr (by decide +kernel) c1146trl_closed c1146trr_closed
theorem c1146t_closed : every (GhostNGram.checkLocal c1146M c1146S 2) c1146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c1146tl c1146tr (by decide +kernel) c1146tl_closed c1146tr_closed
noncomputable def c1146 : VerifiedNonhalting4 := ⟨c1146M,
  GhostNGram.check_neverHalts c1146M c1146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1146t_closed)⟩
noncomputable def c1147M : Machine 4 := unpackMachine4 780651337
noncomputable def c1147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cccf3030c003300ccc30f30c3c0c3000c3030ccc33f0
noncomputable def c1147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3f20cc80f20c380cd3334c0d3304fc13c34fcd
noncomputable def c1147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1147tl c1147tr
noncomputable def c1147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1147t⟩
theorem c1147tl_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tl.values = true := by
  decide +kernel
theorem c1147tr_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147tr.values = true := by
  decide +kernel
theorem c1147t_closed : every (GhostNGram.checkLocal c1147M c1147S 1) c1147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1147tl c1147tr (by decide +kernel) c1147tl_closed c1147tr_closed
noncomputable def c1147 : VerifiedNonhalting4 := ⟨c1147M,
  GhostNGram.check_neverHalts c1147M c1147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1147t_closed)⟩
noncomputable def c1148M : Machine 4 := unpackMachine4 780651357
noncomputable def c1148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc13304c01c3333cc3c073f0c03333000c3030c3c330c
noncomputable def c1148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30fc800e0c380320cc8ccd3034f0d3f340f2
noncomputable def c1148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1148tl c1148tr
noncomputable def c1148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1148t⟩
theorem c1148tl_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tl.values = true := by
  decide +kernel
theorem c1148tr_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148tr.values = true := by
  decide +kernel
theorem c1148t_closed : every (GhostNGram.checkLocal c1148M c1148S 1) c1148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1148tl c1148tr (by decide +kernel) c1148tl_closed c1148tr_closed
noncomputable def c1148 : VerifiedNonhalting4 := ⟨c1148M,
  GhostNGram.check_neverHalts c1148M c1148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1148t_closed)⟩
noncomputable def c1149M : Machine 4 := unpackMachine4 780651397
noncomputable def c1149tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c01fc0730cc3333ccc3c33f000c3030ccc300c
noncomputable def c1149tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd3f34f0dfc34ccdff04c0d3307cc13f07c0d
noncomputable def c1149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1149tll c1149tlr
noncomputable def c1149trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e3c3b3f2303bc0e03cb0f2c0c8332ccc83f2
noncomputable def c1149trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3fccc0f330cfc333ccccf3
noncomputable def c1149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1149trl c1149trr
noncomputable def c1149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1149tl c1149tr
noncomputable def c1149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1149t⟩
theorem c1149tll_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tll.values = true := by
  decide +kernel
theorem c1149tlr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tlr.values = true := by
  decide +kernel
theorem c1149tl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1149tll c1149tlr (by decide +kernel) c1149tll_closed c1149tlr_closed
theorem c1149trl_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149trl.values = true := by
  decide +kernel
theorem c1149trr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149trr.values = true := by
  decide +kernel
theorem c1149tr_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1149trl c1149trr (by decide +kernel) c1149trl_closed c1149trr_closed
theorem c1149t_closed : every (GhostNGram.checkLocal c1149M c1149S 1) c1149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1149tl c1149tr (by decide +kernel) c1149tl_closed c1149tr_closed
noncomputable def c1149 : VerifiedNonhalting4 := ⟨c1149M,
  GhostNGram.check_neverHalts c1149M c1149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1149t_closed)⟩
noncomputable def c1150M : Machine 4 := unpackMachine4 780651437
noncomputable def c1150tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf0700c10cf07c0fccc0f0c0fc00307003cf03c0003c3c0c000300c0c33030303c0c03c
noncomputable def c1150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cdccf34f3cdcc337c0cd0c33433cdc0337f30d00337330dfcf04330d3cc34c0cd
noncomputable def c1150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c1150tll c1150tlr
noncomputable def c1150trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0ecfc38ff0ef3c3b0f0e33c383f0ef0fcb03f230fcbc332c0cc8c33200fc80f0e
noncomputable def c1150trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3cffccfff3f3fcf0ff333fcc3ff3ff3cf3cf33f3cfccf3c33ccccf30f3cc0ff3
noncomputable def c1150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c1150trl c1150trr
noncomputable def c1150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1150tl c1150tr
noncomputable def c1150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1150t⟩
theorem c1150tll_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tll.values = true := by
  decide +kernel
theorem c1150tlr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tlr.values = true := by
  decide +kernel
theorem c1150tl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c1150tll c1150tlr (by decide +kernel) c1150tll_closed c1150tlr_closed
theorem c1150trl_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150trl.values = true := by
  decide +kernel
theorem c1150trr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150trr.values = true := by
  decide +kernel
theorem c1150tr_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c1150trl c1150trr (by decide +kernel) c1150trl_closed c1150trr_closed
theorem c1150t_closed : every (GhostNGram.checkLocal c1150M c1150S 2) c1150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1150tl c1150tr (by decide +kernel) c1150tl_closed c1150tr_closed
noncomputable def c1150 : VerifiedNonhalting4 := ⟨c1150M,
  GhostNGram.check_neverHalts c1150M c1150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1150t_closed)⟩
noncomputable def c1151M : Machine 4 := unpackMachine4 780651457
noncomputable def c1151tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc307300100304c03c000c0c030303c0c0fc
noncomputable def c1151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3730cd0cf34330d0cf0733c1cc03430cd
noncomputable def c1151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1151tll c1151tlr
noncomputable def c1151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccc3f303fcc0cf333c38c0f300fccc30e30038030e00fc80332003cb00f2c0fc80f0e
noncomputable def c1151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1151tl c1151tr
noncomputable def c1151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c1151t⟩
theorem c1151tll_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tll.values = true := by
  decide +kernel
theorem c1151tlr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tlr.values = true := by
  decide +kernel
theorem c1151tl_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1151tll c1151tlr (by decide +kernel) c1151tll_closed c1151tlr_closed
theorem c1151tr_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151tr.values = true := by
  decide +kernel
theorem c1151t_closed : every (GhostNGram.checkLocal c1151M c1151S 2) c1151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1151tl c1151tr (by decide +kernel) c1151tl_closed c1151tr_closed
noncomputable def c1151 : VerifiedNonhalting4 := ⟨c1151M,
  GhostNGram.check_neverHalts c1151M c1151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1151t_closed)⟩
noncomputable def c1152M : Machine 4 := unpackMachine4 780651537
noncomputable def c1152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff33fc03f303cccf30fccfc0cf00fc333000c3030c3c0ff0
noncomputable def c1152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f30fc833203c830e0f34f0d3334fc133043c13034fcd
noncomputable def c1152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1152tl c1152tr
noncomputable def c1152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1152t⟩
theorem c1152tl_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tl.values = true := by
  decide +kernel
theorem c1152tr_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152tr.values = true := by
  decide +kernel
theorem c1152t_closed : every (GhostNGram.checkLocal c1152M c1152S 1) c1152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1152tl c1152tr (by decide +kernel) c1152tl_closed c1152tr_closed
noncomputable def c1152 : VerifiedNonhalting4 := ⟨c1152M,
  GhostNGram.check_neverHalts c1152M c1152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1152t_closed)⟩
noncomputable def c1153M : Machine 4 := unpackMachine4 780651557
noncomputable def c1153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1330733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c1153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3f20c380f33f343323034f0d33340f2
noncomputable def c1153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1153tl c1153tr
noncomputable def c1153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1153t⟩
theorem c1153tl_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tl.values = true := by
  decide +kernel
theorem c1153tr_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153tr.values = true := by
  decide +kernel
theorem c1153t_closed : every (GhostNGram.checkLocal c1153M c1153S 1) c1153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1153tl c1153tr (by decide +kernel) c1153tl_closed c1153tr_closed
noncomputable def c1153 : VerifiedNonhalting4 := ⟨c1153M,
  GhostNGram.check_neverHalts c1153M c1153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1153t_closed)⟩
noncomputable def c1154M : Machine 4 := unpackMachine4 780651597
noncomputable def c1154tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcc0f333cc3f30f000c3030ccc33f0
noncomputable def c1154tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37c0d3c37fc13307cc13f04c0d
noncomputable def c1154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1154tll c1154tlr
noncomputable def c1154trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f20fc8332f334fcdff340f2
noncomputable def c1154trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3f33fcccf33c3bf0e03cfcf3
noncomputable def c1154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1154trl c1154trr
noncomputable def c1154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1154tl c1154tr
noncomputable def c1154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1154t⟩
theorem c1154tll_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tll.values = true := by
  decide +kernel
theorem c1154tlr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tlr.values = true := by
  decide +kernel
theorem c1154tl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1154tll c1154tlr (by decide +kernel) c1154tll_closed c1154tlr_closed
theorem c1154trl_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154trl.values = true := by
  decide +kernel
theorem c1154trr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154trr.values = true := by
  decide +kernel
theorem c1154tr_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1154trl c1154trr (by decide +kernel) c1154trl_closed c1154trr_closed
theorem c1154t_closed : every (GhostNGram.checkLocal c1154M c1154S 1) c1154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1154tl c1154tr (by decide +kernel) c1154tl_closed c1154tr_closed
noncomputable def c1154 : VerifiedNonhalting4 := ⟨c1154M,
  GhostNGram.check_neverHalts c1154M c1154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1154t_closed)⟩
noncomputable def c1155M : Machine 4 := unpackMachine4 783851257
noncomputable def c1155tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc304f0c10030700c10c307c0f030033c030000c0c030303c30001
noncomputable def c1155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c803323cc3430cdcc334f00d0cc34300dccf04f3c1cc037330d
noncomputable def c1155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1155tll c1155tlr
noncomputable def c1155trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc3800f3c3c38cf0e0fc38330eccc3b030e30cc8030e30c380f0e
noncomputable def c1155trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f330fcc3cf3cf3cc03f3033cf0cf3303cc30f3cc3ccccf3
noncomputable def c1155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1155trl c1155trr
noncomputable def c1155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1155tl c1155tr
noncomputable def c1155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1155t⟩
theorem c1155tll_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tll.values = true := by
  decide +kernel
theorem c1155tlr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tlr.values = true := by
  decide +kernel
theorem c1155tl_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1155tll c1155tlr (by decide +kernel) c1155tll_closed c1155tlr_closed
theorem c1155trl_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155trl.values = true := by
  decide +kernel
theorem c1155trr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155trr.values = true := by
  decide +kernel
theorem c1155tr_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1155trl c1155trr (by decide +kernel) c1155trl_closed c1155trr_closed
theorem c1155t_closed : every (GhostNGram.checkLocal c1155M c1155S 2) c1155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1155tl c1155tr (by decide +kernel) c1155tl_closed c1155tr_closed
noncomputable def c1155 : VerifiedNonhalting4 := ⟨c1155M,
  GhostNGram.check_neverHalts c1155M c1155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1155t_closed)⟩
noncomputable def c1156M : Machine 4 := unpackMachine4 783851277
noncomputable def c1156tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0700c10c30730c1f03c0c00c000c0c030303c000c1
noncomputable def c1156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc830cdcc33700320cc37330d3cf04300dcc034f30d
noncomputable def c1156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1156tll c1156tlr
noncomputable def c1156trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccf0e0fc3b3f0e30c380f0e30cc8030ec0c3b0f0e
noncomputable def c1156trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3cf3cc03f3c0fccccf3303cc0cf3c33cc3cf3
noncomputable def c1156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1156trl c1156trr
noncomputable def c1156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c1156tl c1156tr
noncomputable def c1156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1156t⟩
theorem c1156tll_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tll.values = true := by
  decide +kernel
theorem c1156tlr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tlr.values = true := by
  decide +kernel
theorem c1156tl_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1156tll c1156tlr (by decide +kernel) c1156tll_closed c1156tlr_closed
theorem c1156trl_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156trl.values = true := by
  decide +kernel
theorem c1156trr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156trr.values = true := by
  decide +kernel
theorem c1156tr_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1156trl c1156trr (by decide +kernel) c1156trl_closed c1156trr_closed
theorem c1156t_closed : every (GhostNGram.checkLocal c1156M c1156S 2) c1156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c1156tl c1156tr (by decide +kernel) c1156tl_closed c1156tr_closed
noncomputable def c1156 : VerifiedNonhalting4 := ⟨c1156M,
  GhostNGram.check_neverHalts c1156M c1156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1156t_closed)⟩
noncomputable def c1157M : Machine 4 := unpackMachine4 783851297
noncomputable def c1157tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0400c1c0304c00c000c0c0f0f03c03001
noncomputable def c1157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccb30cd00cc8f30d3cf04330dccc3430cd
noncomputable def c1157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1157tll c1157tlr
noncomputable def c1157trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3f0ecfc3b0f0e0003b000e03c38cf0e
noncomputable def c1157trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc03f3c0fcc3cf3033cf0cf3333cf3cf3
noncomputable def c1157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c1157trl c1157trr
noncomputable def c1157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1157tl c1157tr
noncomputable def c1157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1157t⟩
theorem c1157tll_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tll.values = true := by
  decide +kernel
theorem c1157tlr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tlr.values = true := by
  decide +kernel
theorem c1157tl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1157tll c1157tlr (by decide +kernel) c1157tll_closed c1157tlr_closed
theorem c1157trl_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trl.values = true := by
  decide +kernel
theorem c1157trr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157trr.values = true := by
  decide +kernel
theorem c1157tr_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c1157trl c1157trr (by decide +kernel) c1157trl_closed c1157trr_closed
theorem c1157t_closed : every (GhostNGram.checkLocal c1157M c1157S 2) c1157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1157tl c1157tr (by decide +kernel) c1157tl_closed c1157tr_closed
noncomputable def c1157 : VerifiedNonhalting4 := ⟨c1157M,
  GhostNGram.check_neverHalts c1157M c1157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1157t_closed)⟩
noncomputable def c1158M : Machine 4 := unpackMachine4 783851337
noncomputable def c1158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc330cc003300c0c30f30c3c0c3000c3030ccc33f0
noncomputable def c1158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33f343320c38f0d0334fc10304cc13034ccd
noncomputable def c1158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1158tl c1158tr
noncomputable def c1158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1158t⟩
theorem c1158tl_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tl.values = true := by
  decide +kernel
theorem c1158tr_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158tr.values = true := by
  decide +kernel
theorem c1158t_closed : every (GhostNGram.checkLocal c1158M c1158S 1) c1158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1158tl c1158tr (by decide +kernel) c1158tl_closed c1158tr_closed
noncomputable def c1158 : VerifiedNonhalting4 := ⟨c1158M,
  GhostNGram.check_neverHalts c1158M c1158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1158t_closed)⟩
noncomputable def c1159M : Machine 4 := unpackMachine4 783851357
noncomputable def c1159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c040c1c3333cc30073f0c03333000c3030c3c330c
noncomputable def c1159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30c380330cccfcd0cc8f0d3f04c0d333400e
noncomputable def c1159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1159tl c1159tr
noncomputable def c1159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1159t⟩
theorem c1159tl_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tl.values = true := by
  decide +kernel
theorem c1159tr_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159tr.values = true := by
  decide +kernel
theorem c1159t_closed : every (GhostNGram.checkLocal c1159M c1159S 1) c1159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1159tl c1159tr (by decide +kernel) c1159tl_closed c1159tr_closed
noncomputable def c1159 : VerifiedNonhalting4 := ⟨c1159M,
  GhostNGram.check_neverHalts c1159M c1159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1159t_closed)⟩
noncomputable def c1160M : Machine 4 := unpackMachine4 783851397
noncomputable def c1160tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf04f0010030700c1300303001000c0c0f0f03c33001
noncomputable def c1160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x380332c0cc8c3323cc3430cd3cf04330dccc3730cd
noncomputable def c1160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1160tll c1160tlr
noncomputable def c1160trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cc3f0ecfc38003303c3b0f0e30038300ecc038cf0e
noncomputable def c1160trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcf3cf300fcf03f3c33ccccf30c0cf3033033cc3cf3
noncomputable def c1160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1160trl c1160trr
noncomputable def c1160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1160tl c1160tr
noncomputable def c1160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1160t⟩
theorem c1160tll_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tll.values = true := by
  decide +kernel
theorem c1160tlr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tlr.values = true := by
  decide +kernel
theorem c1160tl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1160tll c1160tlr (by decide +kernel) c1160tll_closed c1160tlr_closed
theorem c1160trl_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trl.values = true := by
  decide +kernel
theorem c1160trr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160trr.values = true := by
  decide +kernel
theorem c1160tr_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1160trl c1160trr (by decide +kernel) c1160trl_closed c1160trr_closed
theorem c1160t_closed : every (GhostNGram.checkLocal c1160M c1160S 2) c1160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1160tl c1160tr (by decide +kernel) c1160tl_closed c1160tr_closed
noncomputable def c1160 : VerifiedNonhalting4 := ⟨c1160M,
  GhostNGram.check_neverHalts c1160M c1160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1160t_closed)⟩
noncomputable def c1161M : Machine 4 := unpackMachine4 783851437
noncomputable def c1161tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1000f3003c300f0c0f0000c03030cc0c3c0f0
noncomputable def c1161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0334f30d00334330d0cf0733c13cf07330d
noncomputable def c1161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196801) c1161tll c1161tlr
noncomputable def c1161trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0e03c3b0f0e33c3b03320c33730cd00cc8c332
noncomputable def c1161trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc03f3c0fcc3cf3033cf0cf3333cf3cf3
noncomputable def c1161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c1161trl c1161trr
noncomputable def c1161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1161tl c1161tr
noncomputable def c1161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1161t⟩
theorem c1161tll_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tll.values = true := by
  decide +kernel
theorem c1161tlr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tlr.values = true := by
  decide +kernel
theorem c1161tl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196801) c1161tll c1161tlr (by decide +kernel) c1161tll_closed c1161tlr_closed
theorem c1161trl_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trl.values = true := by
  decide +kernel
theorem c1161trr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161trr.values = true := by
  decide +kernel
theorem c1161tr_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c1161trl c1161trr (by decide +kernel) c1161trl_closed c1161trr_closed
theorem c1161t_closed : every (GhostNGram.checkLocal c1161M c1161S 2) c1161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1161tl c1161tr (by decide +kernel) c1161tl_closed c1161tr_closed
noncomputable def c1161 : VerifiedNonhalting4 := ⟨c1161M,
  GhostNGram.check_neverHalts c1161M c1161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1161t_closed)⟩
noncomputable def c1162M : Machine 4 := unpackMachine4 783851457
noncomputable def c1162tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c1cc00400c1c0304c03c000c0c0f0f03c03001
noncomputable def c1162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccb30cd00cc8f30d3cf04330dccc3430cd
noncomputable def c1162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1162tll c1162tlr
noncomputable def c1162trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333c383f0ecfc380f0e0003b000e3003b0f0e
noncomputable def c1162trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fcc03f3c0fcc3cf3033cf0cf3333cf3cf3
noncomputable def c1162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c1162trl c1162trr
noncomputable def c1162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1162tl c1162tr
noncomputable def c1162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1162t⟩
theorem c1162tll_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tll.values = true := by
  decide +kernel
theorem c1162tlr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tlr.values = true := by
  decide +kernel
theorem c1162tl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1162tll c1162tlr (by decide +kernel) c1162tll_closed c1162tlr_closed
theorem c1162trl_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162trl.values = true := by
  decide +kernel
theorem c1162trr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162trr.values = true := by
  decide +kernel
theorem c1162tr_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c1162trl c1162trr (by decide +kernel) c1162trl_closed c1162trr_closed
theorem c1162t_closed : every (GhostNGram.checkLocal c1162M c1162S 2) c1162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1162tl c1162tr (by decide +kernel) c1162tl_closed c1162tr_closed
noncomputable def c1162 : VerifiedNonhalting4 := ⟨c1162M,
  GhostNGram.check_neverHalts c1162M c1162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1162t_closed)⟩
noncomputable def c1163M : Machine 4 := unpackMachine4 783851497
noncomputable def c1163tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf04f0010030700c1300f03001000c0c0f0f03c33001
noncomputable def c1163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x380332c0cc8c3323cc3430cd3cf04330dccc3730cd
noncomputable def c1163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1163tll c1163tlr
noncomputable def c1163trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cc3f0ecfc38003303c3b0f0e30038300ecc038cf0e
noncomputable def c1163trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3cf3cc03f3c0fccccf3cc0cc0cf3c33cc3cf3
noncomputable def c1163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1163trl c1163trr
noncomputable def c1163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c1163tl c1163tr
noncomputable def c1163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1163t⟩
theorem c1163tll_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tll.values = true := by
  decide +kernel
theorem c1163tlr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tlr.values = true := by
  decide +kernel
theorem c1163tl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1163tll c1163tlr (by decide +kernel) c1163tll_closed c1163tlr_closed
theorem c1163trl_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trl.values = true := by
  decide +kernel
theorem c1163trr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163trr.values = true := by
  decide +kernel
theorem c1163tr_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1163trl c1163trr (by decide +kernel) c1163trl_closed c1163trr_closed
theorem c1163t_closed : every (GhostNGram.checkLocal c1163M c1163S 2) c1163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c1163tl c1163tr (by decide +kernel) c1163tl_closed c1163tr_closed
noncomputable def c1163 : VerifiedNonhalting4 := ⟨c1163M,
  GhostNGram.check_neverHalts c1163M c1163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1163t_closed)⟩
noncomputable def c1164M : Machine 4 := unpackMachine4 783851537
noncomputable def c1164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fc0ff333c3fc303c03f0cf00fc333000c3030c3c33f0
noncomputable def c1164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc3320f34fcd0c38c0d3c343c10304cc13f04ccd
noncomputable def c1164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1164tl c1164tr
noncomputable def c1164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1164t⟩
theorem c1164tl_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tl.values = true := by
  decide +kernel
theorem c1164tr_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164tr.values = true := by
  decide +kernel
theorem c1164t_closed : every (GhostNGram.checkLocal c1164M c1164S 1) c1164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1164tl c1164tr (by decide +kernel) c1164tl_closed c1164tr_closed
noncomputable def c1164 : VerifiedNonhalting4 := ⟨c1164M,
  GhostNGram.check_neverHalts c1164M c1164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1164t_closed)⟩
noncomputable def c1165M : Machine 4 := unpackMachine4 783851557
noncomputable def c1165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c1165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30cc830e03ccccd3f04c0d3c34fcd
noncomputable def c1165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1165tl c1165tr
noncomputable def c1165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1165t⟩
theorem c1165tl_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tl.values = true := by
  decide +kernel
theorem c1165tr_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165tr.values = true := by
  decide +kernel
theorem c1165t_closed : every (GhostNGram.checkLocal c1165M c1165S 1) c1165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1165tl c1165tr (by decide +kernel) c1165tl_closed c1165tr_closed
noncomputable def c1165 : VerifiedNonhalting4 := ⟨c1165M,
  GhostNGram.check_neverHalts c1165M c1165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1165t_closed)⟩
noncomputable def c1166M : Machine 4 := unpackMachine4 783851597
noncomputable def c1166tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c30433c1c030430c1cc307c0f0300f3c030000c0c030303c000c1
noncomputable def c1166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x332c0cc8f30d0c33730cd3c034330d3cf04300dcc037330d
noncomputable def c1166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1166tll c1166tlr
noncomputable def c1166trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0e003cf0f0e33c383f0e0cc3b330e00c3b030e30c380f0e
noncomputable def c1166trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f330fcc3cf3cf3cc03f3033cf0cf3303cc30f3cc3ccccf3
noncomputable def c1166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c1166trl c1166trr
noncomputable def c1166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1166tl c1166tr
noncomputable def c1166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1166t⟩
theorem c1166tll_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tll.values = true := by
  decide +kernel
theorem c1166tlr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tlr.values = true := by
  decide +kernel
theorem c1166tl_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1166tll c1166tlr (by decide +kernel) c1166tll_closed c1166tlr_closed
theorem c1166trl_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166trl.values = true := by
  decide +kernel
theorem c1166trr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166trr.values = true := by
  decide +kernel
theorem c1166tr_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c1166trl c1166trr (by decide +kernel) c1166trl_closed c1166trr_closed
theorem c1166t_closed : every (GhostNGram.checkLocal c1166M c1166S 2) c1166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1166tl c1166tr (by decide +kernel) c1166tl_closed c1166tr_closed
noncomputable def c1166 : VerifiedNonhalting4 := ⟨c1166M,
  GhostNGram.check_neverHalts c1166M c1166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1166t_closed)⟩
noncomputable def c1167M : Machine 4 := unpackMachine4 790251217
noncomputable def c1167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30e03ccf0d3f04c0d0ccb3f0030733000c3030c3c0cc1
noncomputable def c1167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1167t⟩
theorem c1167t_closed : every (GhostNGram.checkLocal c1167M c1167S 1) c1167t.values = true := by
  decide +kernel
noncomputable def c1167 : VerifiedNonhalting4 := ⟨c1167M,
  GhostNGram.check_neverHalts c1167M c1167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1167t_closed)⟩
noncomputable def c1168M : Machine 4 := unpackMachine4 793451217
noncomputable def c1168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc830e3c34fc1303403203073f0000733000c3030c3c0cc1
noncomputable def c1168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1168t⟩
theorem c1168t_closed : every (GhostNGram.checkLocal c1168M c1168S 1) c1168t.values = true := by
  decide +kernel
noncomputable def c1168 : VerifiedNonhalting4 := ⟨c1168M,
  GhostNGram.check_neverHalts c1168M c1168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1168t_closed)⟩
noncomputable def c1169M : Machine 4 := unpackMachine4 796651217
noncomputable def c1169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc380f300c8c0d3c3433233073f0030733000c3030c3c0fc1
noncomputable def c1169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1169t⟩
theorem c1169t_closed : every (GhostNGram.checkLocal c1169M c1169S 1) c1169t.values = true := by
  decide +kernel
noncomputable def c1169 : VerifiedNonhalting4 := ⟨c1169M,
  GhostNGram.check_neverHalts c1169M c1169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1169t_closed)⟩
noncomputable def c1170M : Machine 4 := unpackMachine4 799851217
noncomputable def c1170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c013c070f000c3030ccc33f0
noncomputable def c1170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30e00cc3323f04c0d3c3400e
noncomputable def c1170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1170tl c1170tr
noncomputable def c1170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1170t⟩
theorem c1170tl_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tl.values = true := by
  decide +kernel
theorem c1170tr_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170tr.values = true := by
  decide +kernel
theorem c1170t_closed : every (GhostNGram.checkLocal c1170M c1170S 1) c1170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1170tl c1170tr (by decide +kernel) c1170tl_closed c1170tr_closed
noncomputable def c1170 : VerifiedNonhalting4 := ⟨c1170M,
  GhostNGram.check_neverHalts c1170M c1170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1170t_closed)⟩
noncomputable def c1171M : Machine 4 := unpackMachine4 806251237
noncomputable def c1171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3030c0fc33f03fc00f0c3c033000c3030ccc0cf0
noncomputable def c1171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e03ccf0d0f343320f04fc10f300c13304c0d
noncomputable def c1171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1171tl c1171tr
noncomputable def c1171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1171t⟩
theorem c1171tl_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tl.values = true := by
  decide +kernel
theorem c1171tr_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171tr.values = true := by
  decide +kernel
theorem c1171t_closed : every (GhostNGram.checkLocal c1171M c1171S 1) c1171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1171tl c1171tr (by decide +kernel) c1171tl_closed c1171tr_closed
noncomputable def c1171 : VerifiedNonhalting4 := ⟨c1171M,
  GhostNGram.check_neverHalts c1171M c1171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1171t_closed)⟩
noncomputable def c1172M : Machine 4 := unpackMachine4 806251257
noncomputable def c1172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x103303cc00333f03fc030c33c00f0c3c033000c3030ccc03f0
noncomputable def c1172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80f300c80cd0f343320c3400d30343c10304cc13f04f0d
noncomputable def c1172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c1172tl c1172tr
noncomputable def c1172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1172t⟩
theorem c1172tl_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tl.values = true := by
  decide +kernel
theorem c1172tr_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172tr.values = true := by
  decide +kernel
theorem c1172t_closed : every (GhostNGram.checkLocal c1172M c1172S 1) c1172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c1172tl c1172tr (by decide +kernel) c1172tl_closed c1172tr_closed
noncomputable def c1172 : VerifiedNonhalting4 := ⟨c1172M,
  GhostNGram.check_neverHalts c1172M c1172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1172t_closed)⟩
noncomputable def c1173M : Machine 4 := unpackMachine4 806251277
noncomputable def c1173tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f0f03c030f0cc3c03030000c0c030f00c0c0f0
noncomputable def c1173tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3300cc30330300cccfc0f3f00003000cc
noncomputable def c1173tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1173tlll c1173tllr
noncomputable def c1173tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf04f0c10cf0430c130f3000c1c030730c1
noncomputable def c1173tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3400cdc0337330d0c034f00d0cc34f30d
noncomputable def c1173tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c1173tlrl c1173tlrr
noncomputable def c1173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c1173tll c1173tlr
noncomputable def c1173trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3233f343fcdcff340fcd30f3433cdccf370fcd
noncomputable def c1173trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf8033ec0cf8003e00ccb033230ccb003e
noncomputable def c1173trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1173trll c1173trlr
noncomputable def c1173trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fb3f3e003f8cf3ecccf80f3ec3cf83f3e
noncomputable def c1173trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3ccccf30f3cc0cf3c03cc30f3cc3cf0cf3
noncomputable def c1173trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c1173trrl c1173trrr
noncomputable def c1173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1173trl c1173trr
noncomputable def c1173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1173tl c1173tr
noncomputable def c1173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1173t⟩
theorem c1173tlll_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tlll.values = true := by
  decide +kernel
theorem c1173tllr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tllr.values = true := by
  decide +kernel
theorem c1173tll_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1173tlll c1173tllr (by decide +kernel) c1173tlll_closed c1173tllr_closed
theorem c1173tlrl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tlrl.values = true := by
  decide +kernel
theorem c1173tlrr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tlrr.values = true := by
  decide +kernel
theorem c1173tlr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c1173tlrl c1173tlrr (by decide +kernel) c1173tlrl_closed c1173tlrr_closed
theorem c1173tl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c1173tll c1173tlr (by decide +kernel) c1173tll_closed c1173tlr_closed
theorem c1173trll_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trll.values = true := by
  decide +kernel
theorem c1173trlr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trlr.values = true := by
  decide +kernel
theorem c1173trl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1173trll c1173trlr (by decide +kernel) c1173trll_closed c1173trlr_closed
theorem c1173trrl_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trrl.values = true := by
  decide +kernel
theorem c1173trrr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trrr.values = true := by
  decide +kernel
theorem c1173trr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c1173trrl c1173trrr (by decide +kernel) c1173trrl_closed c1173trrr_closed
theorem c1173tr_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1173trl c1173trr (by decide +kernel) c1173trl_closed c1173trr_closed
theorem c1173t_closed : every (GhostNGram.checkLocal c1173M c1173S 2) c1173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1173tl c1173tr (by decide +kernel) c1173tl_closed c1173tr_closed
noncomputable def c1173 : VerifiedNonhalting4 := ⟨c1173M,
  GhostNGram.check_neverHalts c1173M c1173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1173t_closed)⟩
noncomputable def c1174M : Machine 4 := unpackMachine4 806251337
noncomputable def c1174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc33c33f03fc333000c30300cc30f0
noncomputable def c1174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f343320cf8c0d0304cc13f04f0d
noncomputable def c1174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1174tl c1174tr
noncomputable def c1174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1174t⟩
theorem c1174tl_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tl.values = true := by
  decide +kernel
theorem c1174tr_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174tr.values = true := by
  decide +kernel
theorem c1174t_closed : every (GhostNGram.checkLocal c1174M c1174S 1) c1174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1174tl c1174tr (by decide +kernel) c1174tl_closed c1174tr_closed
noncomputable def c1174 : VerifiedNonhalting4 := ⟨c1174M,
  GhostNGram.check_neverHalts c1174M c1174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1174t_closed)⟩
noncomputable def c1175M : Machine 4 := unpackMachine4 806251357
noncomputable def c1175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc04ff003303ccc3c0cf000c3030ccc33f0
noncomputable def c1175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c83320cf8f0d3304fc130343cd
noncomputable def c1175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1175tl c1175tr
noncomputable def c1175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1175t⟩
theorem c1175tl_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tl.values = true := by
  decide +kernel
theorem c1175tr_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175tr.values = true := by
  decide +kernel
theorem c1175t_closed : every (GhostNGram.checkLocal c1175M c1175S 1) c1175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1175tl c1175tr (by decide +kernel) c1175tl_closed c1175tr_closed
noncomputable def c1175 : VerifiedNonhalting4 := ⟨c1175M,
  GhostNGram.check_neverHalts c1175M c1175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1175t_closed)⟩
noncomputable def c1176M : Machine 4 := unpackMachine4 806251377
noncomputable def c1176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc0ff003330f000c3030ccc0cf0
noncomputable def c1176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3320cf8f0d3304fc130343cd
noncomputable def c1176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1176tl c1176tr
noncomputable def c1176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1176t⟩
theorem c1176tl_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tl.values = true := by
  decide +kernel
theorem c1176tr_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176tr.values = true := by
  decide +kernel
theorem c1176t_closed : every (GhostNGram.checkLocal c1176M c1176S 1) c1176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1176tl c1176tr (by decide +kernel) c1176tl_closed c1176tr_closed
noncomputable def c1176 : VerifiedNonhalting4 := ⟨c1176M,
  GhostNGram.check_neverHalts c1176M c1176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1176t_closed)⟩
noncomputable def c1177M : Machine 4 := unpackMachine4 806251397
noncomputable def c1177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc0ff003330f000c3030ccc0cf0
noncomputable def c1177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cc833e0cccf0d3304fc130343cd
noncomputable def c1177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1177tl c1177tr
noncomputable def c1177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1177t⟩
theorem c1177tl_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tl.values = true := by
  decide +kernel
theorem c1177tr_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177tr.values = true := by
  decide +kernel
theorem c1177t_closed : every (GhostNGram.checkLocal c1177M c1177S 1) c1177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1177tl c1177tr (by decide +kernel) c1177tl_closed c1177tr_closed
noncomputable def c1177 : VerifiedNonhalting4 := ⟨c1177M,
  GhostNGram.check_neverHalts c1177M c1177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1177t_closed)⟩
noncomputable def c1178M : Machine 4 := unpackMachine4 806251437
noncomputable def c1178tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3f0f03c0c3f3003cfcfc0003cf00f333f0f03c033f0fc0c000300c0c33030303c0f3f0
noncomputable def c1178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cdfcc3400cdccc37f3c10cc34f30dccf0700c10cf07c3fcc0ff0c3fc00304f3c1
noncomputable def c1178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1178tll c1178tlr
noncomputable def c1178trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c332c0cc8c332fff373fcd3ff340332f3f370fcd33f37f0cdf0334f0cd03f343fcd
noncomputable def c1178trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcf3cf3ccfcf3f33cf0cf3333cc3cf3ffcfb3f3e3fcfbcf3ec3cf8cf3e0fcf80cf3
noncomputable def c1178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c1178trl c1178trr
noncomputable def c1178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1178tl c1178tr
noncomputable def c1178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1178t⟩
theorem c1178tll_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tll.values = true := by
  decide +kernel
theorem c1178tlr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tlr.values = true := by
  decide +kernel
theorem c1178tl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1178tll c1178tlr (by decide +kernel) c1178tll_closed c1178tlr_closed
theorem c1178trl_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trl.values = true := by
  decide +kernel
theorem c1178trr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178trr.values = true := by
  decide +kernel
theorem c1178tr_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c1178trl c1178trr (by decide +kernel) c1178trl_closed c1178trr_closed
theorem c1178t_closed : every (GhostNGram.checkLocal c1178M c1178S 2) c1178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1178tl c1178tr (by decide +kernel) c1178tl_closed c1178tr_closed
noncomputable def c1178 : VerifiedNonhalting4 := ⟨c1178M,
  GhostNGram.check_neverHalts c1178M c1178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1178t_closed)⟩
noncomputable def c1179M : Machine 4 := unpackMachine4 806251457
noncomputable def c1179tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f003fc3cfc0003cc00f3c0f00cfc33030000c03030303c333f0
noncomputable def c1179tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3400cd3cf04330dccc3700c10cf07300130ff030010030733c1
noncomputable def c1179tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197628) c1179tll c1179tlr
noncomputable def c1179trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc8003ecff340332c0ccb0fcd33f3730cd3033430cd03f343fcd
noncomputable def c1179trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3cf3cc0cf3c33ccccf333cf83f3e300f80f3ec3cfb3f3e
noncomputable def c1179tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c1179trl c1179trr
noncomputable def c1179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1179tl c1179tr
noncomputable def c1179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c1179t⟩
theorem c1179tll_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tll.values = true := by
  decide +kernel
theorem c1179tlr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tlr.values = true := by
  decide +kernel
theorem c1179tl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197628) c1179tll c1179tlr (by decide +kernel) c1179tll_closed c1179tlr_closed
theorem c1179trl_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trl.values = true := by
  decide +kernel
theorem c1179trr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179trr.values = true := by
  decide +kernel
theorem c1179tr_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c1179trl c1179trr (by decide +kernel) c1179trl_closed c1179trr_closed
theorem c1179t_closed : every (GhostNGram.checkLocal c1179M c1179S 2) c1179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1179tl c1179tr (by decide +kernel) c1179tl_closed c1179tr_closed
noncomputable def c1179 : VerifiedNonhalting4 := ⟨c1179M,
  GhostNGram.check_neverHalts c1179M c1179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1179t_closed)⟩
noncomputable def c1180M : Machine 4 := unpackMachine4 806251537
noncomputable def c1180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33f03fc00fcc3c0cf000c3030ccc03f0
noncomputable def c1180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f343320cf8c0d33043c13f04f0d
noncomputable def c1180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1180tl c1180tr
noncomputable def c1180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1180t⟩
theorem c1180tl_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tl.values = true := by
  decide +kernel
theorem c1180tr_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180tr.values = true := by
  decide +kernel
theorem c1180t_closed : every (GhostNGram.checkLocal c1180M c1180S 1) c1180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1180tl c1180tr (by decide +kernel) c1180tl_closed c1180tr_closed
noncomputable def c1180 : VerifiedNonhalting4 := ⟨c1180M,
  GhostNGram.check_neverHalts c1180M c1180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1180t_closed)⟩
noncomputable def c1181M : Machine 4 := unpackMachine4 806251557
noncomputable def c1181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccfc0ff003f30f000c3030ccc0cf0
noncomputable def c1181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30f343320cf8c0d33043c13f04f0d
noncomputable def c1181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1181tl c1181tr
noncomputable def c1181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1181t⟩
theorem c1181tl_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tl.values = true := by
  decide +kernel
theorem c1181tr_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181tr.values = true := by
  decide +kernel
theorem c1181t_closed : every (GhostNGram.checkLocal c1181M c1181S 1) c1181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1181tl c1181tr (by decide +kernel) c1181tl_closed c1181tr_closed
noncomputable def c1181 : VerifiedNonhalting4 := ⟨c1181M,
  GhostNGram.check_neverHalts c1181M c1181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1181t_closed)⟩
noncomputable def c1182M : Machine 4 := unpackMachine4 806251597
noncomputable def c1182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3c33f03fc30f000c3030ccc0cf0
noncomputable def c1182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc10304cc1f3043fcccf00fcc3f33fc
noncomputable def c1182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c1182tll c1182tlr
noncomputable def c1182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcdf3343cd3f37f0d3037c0d3c34ccd
noncomputable def c1182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f30cf8f3efcf8cf3
noncomputable def c1182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1182trl c1182trr
noncomputable def c1182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1182tl c1182tr
noncomputable def c1182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1182t⟩
theorem c1182tll_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tll.values = true := by
  decide +kernel
theorem c1182tlr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tlr.values = true := by
  decide +kernel
theorem c1182tl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c1182tll c1182tlr (by decide +kernel) c1182tll_closed c1182tlr_closed
theorem c1182trl_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182trl.values = true := by
  decide +kernel
theorem c1182trr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182trr.values = true := by
  decide +kernel
theorem c1182tr_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1182trl c1182trr (by decide +kernel) c1182trl_closed c1182trr_closed
theorem c1182t_closed : every (GhostNGram.checkLocal c1182M c1182S 1) c1182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1182tl c1182tr (by decide +kernel) c1182tl_closed c1182tr_closed
noncomputable def c1182 : VerifiedNonhalting4 := ⟨c1182M,
  GhostNGram.check_neverHalts c1182M c1182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1182t_closed)⟩
noncomputable def c1183M : Machine 4 := unpackMachine4 809451217
noncomputable def c1183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccf0d3f04c0d0ccb3f0030733000c3030c3c0cc1
noncomputable def c1183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1183t⟩
theorem c1183t_closed : every (GhostNGram.checkLocal c1183M c1183S 1) c1183t.values = true := by
  decide +kernel
noncomputable def c1183 : VerifiedNonhalting4 := ⟨c1183M,
  GhostNGram.check_neverHalts c1183M c1183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1183t_closed)⟩
noncomputable def c1184M : Machine 4 := unpackMachine4 4652651217
noncomputable def c1184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df034fc13307cc1ff073f0030733000c3030c3c30c1
noncomputable def c1184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc803e33cbcf23fcb3323ccbc32fc34c320ccbf32
noncomputable def c1184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1184tll c1184tlr
noncomputable def c1184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe3ffbcfec3f8cfe0ff8f3efcf833e30fbc3eccf80fe
noncomputable def c1184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33ccf303cf0f3f3ccccf
noncomputable def c1184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1184trl c1184trr
noncomputable def c1184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1184tl c1184tr
noncomputable def c1184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1184t⟩
theorem c1184tll_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tll.values = true := by
  decide +kernel
theorem c1184tlr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tlr.values = true := by
  decide +kernel
theorem c1184tl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1184tll c1184tlr (by decide +kernel) c1184tll_closed c1184tlr_closed
theorem c1184trl_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trl.values = true := by
  decide +kernel
theorem c1184trr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184trr.values = true := by
  decide +kernel
theorem c1184tr_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1184trl c1184trr (by decide +kernel) c1184trl_closed c1184trr_closed
theorem c1184t_closed : every (GhostNGram.checkLocal c1184M c1184S 1) c1184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1184tl c1184tr (by decide +kernel) c1184tl_closed c1184tr_closed
noncomputable def c1184 : VerifiedNonhalting4 := ⟨c1184M,
  GhostNGram.check_neverHalts c1184M c1184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1184t_closed)⟩
noncomputable def c1185M : Machine 4 := unpackMachine4 5932651217
noncomputable def c1185tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc8330d0c0c800c1000c0c0f00c00433c1
noncomputable def c1185tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c0cf3000f80f3e000cc000f
noncomputable def c1185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c1185tl c1185tr
noncomputable def c1185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c1185t⟩
theorem c1185tl_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tl.values = true := by
  decide +kernel
theorem c1185tr_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185tr.values = true := by
  decide +kernel
theorem c1185t_closed : every (GhostNGram.checkLocal c1185M c1185S 2) c1185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c1185tl c1185tr (by decide +kernel) c1185tl_closed c1185tr_closed
noncomputable def c1185 : VerifiedNonhalting4 := ⟨c1185M,
  GhostNGram.check_neverHalts c1185M c1185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1185t_closed)⟩
noncomputable def c1186M : Machine 4 := unpackMachine4 8492651217
noncomputable def c1186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33073f0030733000c30300cc30f0
noncomputable def c1186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33e03cccf23034f0d0cc8ff2
noncomputable def c1186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1186tl c1186tr
noncomputable def c1186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1186t⟩
theorem c1186tl_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tl.values = true := by
  decide +kernel
theorem c1186tr_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186tr.values = true := by
  decide +kernel
theorem c1186t_closed : every (GhostNGram.checkLocal c1186M c1186S 1) c1186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1186tl c1186tr (by decide +kernel) c1186tl_closed c1186tr_closed
noncomputable def c1186 : VerifiedNonhalting4 := ⟨c1186M,
  GhostNGram.check_neverHalts c1186M c1186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1186t_closed)⟩
noncomputable def c1187M : Machine 4 := unpackMachine4 9772651217
noncomputable def c1187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc10c040c133070f000c3030ccc33f0
noncomputable def c1187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33e03cccf23c340320cc8ff2
noncomputable def c1187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1187tl c1187tr
noncomputable def c1187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1187t⟩
theorem c1187tl_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tl.values = true := by
  decide +kernel
theorem c1187tr_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187tr.values = true := by
  decide +kernel
theorem c1187t_closed : every (GhostNGram.checkLocal c1187M c1187S 1) c1187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1187tl c1187tr (by decide +kernel) c1187tl_closed c1187tr_closed
noncomputable def c1187 : VerifiedNonhalting4 := ⟨c1187M,
  GhostNGram.check_neverHalts c1187M c1187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1187t_closed)⟩
noncomputable def c1188M : Machine 4 := unpackMachine4 11052651217
noncomputable def c1188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c33e03cccf23c343323fc8fc10304cc1c3c0030c0c3330cfc0c0d
noncomputable def c1188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1188t⟩
theorem c1188t_closed : every (GhostNGram.checkLocal c1188M c1188S 1) c1188t.values = true := by
  decide +kernel
noncomputable def c1188 : VerifiedNonhalting4 := ⟨c1188M,
  GhostNGram.check_neverHalts c1188M c1188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1188t_closed)⟩
noncomputable def c1189M : Machine 4 := unpackMachine4 12332651217
noncomputable def c1189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f040c133070f000c3030ccc33f0
noncomputable def c1189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c33303ccff23c3433233c833e
noncomputable def c1189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1189tl c1189tr
noncomputable def c1189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1189t⟩
theorem c1189tl_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tl.values = true := by
  decide +kernel
theorem c1189tr_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189tr.values = true := by
  decide +kernel
theorem c1189t_closed : every (GhostNGram.checkLocal c1189M c1189S 1) c1189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1189tl c1189tr (by decide +kernel) c1189tl_closed c1189tr_closed
noncomputable def c1189 : VerifiedNonhalting4 := ⟨c1189M,
  GhostNGram.check_neverHalts c1189M c1189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1189t_closed)⟩
noncomputable def c1190M : Machine 4 := unpackMachine4 17452651217
noncomputable def c1190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c8332fcc8f0dff04c0df0cbcc10304cc1c3c0030c0c3330cfc0fc1
noncomputable def c1190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffff80f3f3ffcfefcf8cfe0cf8ff2ffcbc3e3cf8ffe
noncomputable def c1190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1190tl c1190tr
noncomputable def c1190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1190t⟩
theorem c1190tl_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tl.values = true := by
  decide +kernel
theorem c1190tr_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190tr.values = true := by
  decide +kernel
theorem c1190t_closed : every (GhostNGram.checkLocal c1190M c1190S 1) c1190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1190tl c1190tr (by decide +kernel) c1190tl_closed c1190tr_closed
noncomputable def c1190 : VerifiedNonhalting4 := ⟨c1190M,
  GhostNGram.check_neverHalts c1190M c1190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1190t_closed)⟩
noncomputable def c1191M : Machine 4 := unpackMachine4 18732651217
noncomputable def c1191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f20cc37f03200cc800c1000c0c0f0fc00433c1
noncomputable def c1191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff3c3fff0ff0cffc0cf3fc0f80f3efc0cff03f
noncomputable def c1191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1191tl c1191tr
noncomputable def c1191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c1191t⟩
theorem c1191tl_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tl.values = true := by
  decide +kernel
theorem c1191tr_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191tr.values = true := by
  decide +kernel
theorem c1191t_closed : every (GhostNGram.checkLocal c1191M c1191S 2) c1191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1191tl c1191tr (by decide +kernel) c1191tl_closed c1191tr_closed
noncomputable def c1191 : VerifiedNonhalting4 := ⟨c1191M,
  GhostNGram.check_neverHalts c1191M c1191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1191t_closed)⟩
noncomputable def c1192M : Machine 4 := unpackMachine4 21292651217
noncomputable def c1192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1cfc00c133070f000c3030ccc03f0
noncomputable def c1192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33e03cccf23034f0d0cc8ff2
noncomputable def c1192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1192tl c1192tr
noncomputable def c1192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1192t⟩
theorem c1192tl_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tl.values = true := by
  decide +kernel
theorem c1192tr_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192tr.values = true := by
  decide +kernel
theorem c1192t_closed : every (GhostNGram.checkLocal c1192M c1192S 1) c1192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1192tl c1192tr (by decide +kernel) c1192tl_closed c1192tr_closed
noncomputable def c1192 : VerifiedNonhalting4 := ⟨c1192M,
  GhostNGram.check_neverHalts c1192M c1192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1192t_closed)⟩
noncomputable def c1193M : Machine 4 := unpackMachine4 22572651217
noncomputable def c1193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c133070f000c3030ccc33f0
noncomputable def c1193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33e03cccf23034f0d0cc8ff2
noncomputable def c1193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1193tl c1193tr
noncomputable def c1193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1193t⟩
theorem c1193tl_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tl.values = true := by
  decide +kernel
theorem c1193tr_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193tr.values = true := by
  decide +kernel
theorem c1193t_closed : every (GhostNGram.checkLocal c1193M c1193S 1) c1193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1193tl c1193tr (by decide +kernel) c1193tl_closed c1193tr_closed
noncomputable def c1193 : VerifiedNonhalting4 := ⟨c1193M,
  GhostNGram.check_neverHalts c1193M c1193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1193t_closed)⟩
noncomputable def c1194M : Machine 4 := unpackMachine4 815851257
noncomputable def c1194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00d0cc34f0c1fc30433c1f00330001000c3c030303c000c1
noncomputable def c1194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccf0f3fc3cc0cf33ccfbf33ef00c803320ccf80f3e
noncomputable def c1194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1194tl c1194tr
noncomputable def c1194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 5 3 2 0x3f3c3f00), c1194t⟩
theorem c1194tl_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tl.values = true := by
  decide +kernel
theorem c1194tr_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194tr.values = true := by
  decide +kernel
theorem c1194t_closed : every (GhostNGram.checkLocal c1194M c1194S 2) c1194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1194tl c1194tr (by decide +kernel) c1194tl_closed c1194tr_closed
noncomputable def c1194 : VerifiedNonhalting4 := ⟨c1194M,
  GhostNGram.check_neverHalts c1194M c1194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1194t_closed)⟩
noncomputable def c1195M : Machine 4 := unpackMachine4 815851277
noncomputable def c1195tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30400c10c304c0f0000c0c030f00c3c00c
noncomputable def c1195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c337f00d0cc37300dfc30433c1ccf04f00d
noncomputable def c1195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1195tll c1195tlr
noncomputable def c1195trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf8f33efccf8333e00cc8033ef0cfb333e
noncomputable def c1195trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcc0cf30cfccf0f3f03cc30f3cc3cff0f3
noncomputable def c1195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249662) c1195trl c1195trr
noncomputable def c1195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1195tl c1195tr
noncomputable def c1195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1195t⟩
theorem c1195tll_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tll.values = true := by
  decide +kernel
theorem c1195tlr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tlr.values = true := by
  decide +kernel
theorem c1195tl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1195tll c1195tlr (by decide +kernel) c1195tll_closed c1195tlr_closed
theorem c1195trl_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trl.values = true := by
  decide +kernel
theorem c1195trr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195trr.values = true := by
  decide +kernel
theorem c1195tr_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249662) c1195trl c1195trr (by decide +kernel) c1195trl_closed c1195trr_closed
theorem c1195t_closed : every (GhostNGram.checkLocal c1195M c1195S 2) c1195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1195tl c1195tr (by decide +kernel) c1195tl_closed c1195tr_closed
noncomputable def c1195 : VerifiedNonhalting4 := ⟨c1195M,
  GhostNGram.check_neverHalts c1195M c1195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1195t_closed)⟩
noncomputable def c1196M : Machine 4 := unpackMachine4 815851297
noncomputable def c1196tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c1ccf07f0010030700c1f00303001000c0c0f0f03c0f001
noncomputable def c1196tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ec00f80332c0ccbc332fcc34f0cdfcf04330dccc37f0cd
noncomputable def c1196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c1196tll c1196tlr
noncomputable def c1196trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3ec00cc3f3ecfcf8ff3e03cfb0f3ecc0f8f03efc0fbcf3e
noncomputable def c1196trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcffcf30cfcf33f3c33cfccf33c0cff033033ccfcf3
noncomputable def c1196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c1196trl c1196trr
noncomputable def c1196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1196tl c1196tr
noncomputable def c1196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1196t⟩
theorem c1196tll_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tll.values = true := by
  decide +kernel
theorem c1196tlr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tlr.values = true := by
  decide +kernel
theorem c1196tl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c1196tll c1196tlr (by decide +kernel) c1196tll_closed c1196tlr_closed
theorem c1196trl_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196trl.values = true := by
  decide +kernel
theorem c1196trr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196trr.values = true := by
  decide +kernel
theorem c1196tr_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c1196trl c1196trr (by decide +kernel) c1196trl_closed c1196trr_closed
theorem c1196t_closed : every (GhostNGram.checkLocal c1196M c1196S 2) c1196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1196tl c1196tr (by decide +kernel) c1196tl_closed c1196tr_closed
noncomputable def c1196 : VerifiedNonhalting4 := ⟨c1196M,
  GhostNGram.check_neverHalts c1196M c1196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1196t_closed)⟩
noncomputable def c1197M : Machine 4 := unpackMachine4 815851337
noncomputable def c1197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03cc3f30c3c3c3000c303030c3330
noncomputable def c1197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3040c133070ccc03030ccc333cc
noncomputable def c1197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12) c1197tll c1197tlr
noncomputable def c1197trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0334ccdf334f0dff04c0df037f0d
noncomputable def c1197trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f30cf8f3efcf8cf3
noncomputable def c1197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1197trl c1197trr
noncomputable def c1197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1197tl c1197tr
noncomputable def c1197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1197t⟩
theorem c1197tll_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tll.values = true := by
  decide +kernel
theorem c1197tlr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tlr.values = true := by
  decide +kernel
theorem c1197tl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12) c1197tll c1197tlr (by decide +kernel) c1197tll_closed c1197tlr_closed
theorem c1197trl_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197trl.values = true := by
  decide +kernel
theorem c1197trr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197trr.values = true := by
  decide +kernel
theorem c1197tr_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1197trl c1197trr (by decide +kernel) c1197trl_closed c1197trr_closed
theorem c1197t_closed : every (GhostNGram.checkLocal c1197M c1197S 1) c1197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1197tl c1197tr (by decide +kernel) c1197tl_closed c1197tr_closed
noncomputable def c1197 : VerifiedNonhalting4 := ⟨c1197M,
  GhostNGram.check_neverHalts c1197M c1197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1197t_closed)⟩
noncomputable def c1198M : Machine 4 := unpackMachine4 815851357
noncomputable def c1198tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300730cc3333ccc3c33f000c3030ccc300c
noncomputable def c1198tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d3f07fc13034cc13c07f010307cc1
noncomputable def c1198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1198tll c1198tlr
noncomputable def c1198trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e30fbc3e0cf8332fc37ccdff3403e
noncomputable def c1198trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcff3330cfc333ccc0f3
noncomputable def c1198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1198trl c1198trr
noncomputable def c1198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1198tl c1198tr
noncomputable def c1198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1198t⟩
theorem c1198tll_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tll.values = true := by
  decide +kernel
theorem c1198tlr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tlr.values = true := by
  decide +kernel
theorem c1198tl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1198tll c1198tlr (by decide +kernel) c1198tll_closed c1198tlr_closed
theorem c1198trl_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198trl.values = true := by
  decide +kernel
theorem c1198trr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198trr.values = true := by
  decide +kernel
theorem c1198tr_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1198trl c1198trr (by decide +kernel) c1198trl_closed c1198trr_closed
theorem c1198t_closed : every (GhostNGram.checkLocal c1198M c1198S 1) c1198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1198tl c1198tr (by decide +kernel) c1198tl_closed c1198tr_closed
noncomputable def c1198 : VerifiedNonhalting4 := ⟨c1198M,
  GhostNGram.check_neverHalts c1198M c1198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1198t_closed)⟩
noncomputable def c1199M : Machine 4 := unpackMachine4 815851397
noncomputable def c1199tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccc03330cc3330f000c3030ccc33f0
noncomputable def c1199tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037fc13037cc1fc040c13304fc1
noncomputable def c1199tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1199tll c1199tlr
noncomputable def c1199trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef0f833e3cf8332fc37ccdff34c3e
noncomputable def c1199trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3f0ccf33fccccf3
noncomputable def c1199tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1199trl c1199trr
noncomputable def c1199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1199tl c1199tr
noncomputable def c1199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1199t⟩
theorem c1199tll_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tll.values = true := by
  decide +kernel
theorem c1199tlr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tlr.values = true := by
  decide +kernel
theorem c1199tl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1199tll c1199tlr (by decide +kernel) c1199tll_closed c1199tlr_closed
theorem c1199trl_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199trl.values = true := by
  decide +kernel
theorem c1199trr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199trr.values = true := by
  decide +kernel
theorem c1199tr_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1199trl c1199trr (by decide +kernel) c1199trl_closed c1199trr_closed
theorem c1199t_closed : every (GhostNGram.checkLocal c1199M c1199S 1) c1199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1199tl c1199tr (by decide +kernel) c1199tl_closed c1199tr_closed
noncomputable def c1199 : VerifiedNonhalting4 := ⟨c1199M,
  GhostNGram.check_neverHalts c1199M c1199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1199t_closed)⟩
noncomputable def c1200M : Machine 4 := unpackMachine4 815851437
noncomputable def c1200tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0307003cf00f000c1303c3c0f0000c03030cc0c0003c
noncomputable def c1200tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cdfcc3400cdc0334330dccf04f3c1fcf07330d
noncomputable def c1200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c1200tll c1200tlr
noncomputable def c1200trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcfbcf3e0fcfb3f3ef0cc80f3efc3340332c0ccb0f3e
noncomputable def c1200trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f30cfcf33f33cfccfcf3033cf0cf3f33cffcf3
noncomputable def c1200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261950) c1200trl c1200trr
noncomputable def c1200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1200tl c1200tr
noncomputable def c1200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c1200t⟩
theorem c1200tll_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tll.values = true := by
  decide +kernel
theorem c1200tlr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tlr.values = true := by
  decide +kernel
theorem c1200tl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c1200tll c1200tlr (by decide +kernel) c1200tll_closed c1200tlr_closed
theorem c1200trl_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200trl.values = true := by
  decide +kernel
theorem c1200trr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200trr.values = true := by
  decide +kernel
theorem c1200tr_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261950) c1200trl c1200trr (by decide +kernel) c1200trl_closed c1200trr_closed
theorem c1200t_closed : every (GhostNGram.checkLocal c1200M c1200S 2) c1200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1200tl c1200tr (by decide +kernel) c1200tl_closed c1200tr_closed
noncomputable def c1200 : VerifiedNonhalting4 := ⟨c1200M,
  GhostNGram.check_neverHalts c1200M c1200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1200t_closed)⟩
noncomputable def c1201M : Machine 4 := unpackMachine4 815851457
noncomputable def c1201tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33403320cf0733c10cc34f001fc007c03c000c0c0f0cc00400c1
noncomputable def c1201tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcf33f33c0cff033033cc0f3ef3cf8f03e0c0fb303efc0fb3033
noncomputable def c1201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1201tl c1201tr
noncomputable def c1201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1201t⟩
theorem c1201tl_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tl.values = true := by
  decide +kernel
theorem c1201tr_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201tr.values = true := by
  decide +kernel
theorem c1201t_closed : every (GhostNGram.checkLocal c1201M c1201S 2) c1201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1201tl c1201tr (by decide +kernel) c1201tl_closed c1201tr_closed
noncomputable def c1201 : VerifiedNonhalting4 := ⟨c1201M,
  GhostNGram.check_neverHalts c1201M c1201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1201t_closed)⟩
noncomputable def c1202M : Machine 4 := unpackMachine4 815851497
noncomputable def c1202tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cd00cc833c1ccf04330d3c007f001000c0c0f0f00f000c1
noncomputable def c1202tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfccf033fc0cc0cf303cfbcf3ecc0f8f03efc0fb3033
noncomputable def c1202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1202tl c1202tr
noncomputable def c1202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcfcc3f00), c1202t⟩
theorem c1202tl_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tl.values = true := by
  decide +kernel
theorem c1202tr_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202tr.values = true := by
  decide +kernel
theorem c1202t_closed : every (GhostNGram.checkLocal c1202M c1202S 2) c1202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1202tl c1202tr (by decide +kernel) c1202tl_closed c1202tr_closed
noncomputable def c1202 : VerifiedNonhalting4 := ⟨c1202M,
  GhostNGram.check_neverHalts c1202M c1202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1202t_closed)⟩
noncomputable def c1203M : Machine 4 := unpackMachine4 815851537
noncomputable def c1203tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c3030ccc0cf0
noncomputable def c1203tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1cff00c133070fcc0f333c03f03fc
noncomputable def c1203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c1203tll c1203tlr
noncomputable def c1203trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdfc37ccd0f37c0d3f07fc13034f0d
noncomputable def c1203trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcff3e0cc833e3cf80f3
noncomputable def c1203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1203trl c1203trr
noncomputable def c1203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1203tl c1203tr
noncomputable def c1203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1203t⟩
theorem c1203tll_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tll.values = true := by
  decide +kernel
theorem c1203tlr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tlr.values = true := by
  decide +kernel
theorem c1203tl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c1203tll c1203tlr (by decide +kernel) c1203tll_closed c1203tlr_closed
theorem c1203trl_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203trl.values = true := by
  decide +kernel
theorem c1203trr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203trr.values = true := by
  decide +kernel
theorem c1203tr_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1203trl c1203trr (by decide +kernel) c1203trl_closed c1203trr_closed
theorem c1203t_closed : every (GhostNGram.checkLocal c1203M c1203S 1) c1203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1203tl c1203tr (by decide +kernel) c1203tl_closed c1203tr_closed
noncomputable def c1203 : VerifiedNonhalting4 := ⟨c1203M,
  GhostNGram.check_neverHalts c1203M c1203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1203t_closed)⟩
noncomputable def c1204M : Machine 4 := unpackMachine4 815851557
noncomputable def c1204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f07fc133073fc0307cc1ccf33f0c0f333000c3030c3c30fc
noncomputable def c1204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cff3e03cfcf30cfbfcd0ccbf0df034f0df334f3e
noncomputable def c1204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1204tl c1204tr
noncomputable def c1204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1204t⟩
theorem c1204tl_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tl.values = true := by
  decide +kernel
theorem c1204tr_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204tr.values = true := by
  decide +kernel
theorem c1204t_closed : every (GhostNGram.checkLocal c1204M c1204S 1) c1204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1204tl c1204tr (by decide +kernel) c1204tl_closed c1204tr_closed
noncomputable def c1204 : VerifiedNonhalting4 := ⟨c1204M,
  GhostNGram.check_neverHalts c1204M c1204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1204t_closed)⟩
noncomputable def c1205M : Machine 4 := unpackMachine4 815851597
noncomputable def c1205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f07fc133073fc0307cc1ccf33f0c0f333000c3030c3c30fc
noncomputable def c1205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cff3e03cfcf30cfbfcd0ccbf0df034f0df334f3e
noncomputable def c1205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1205tl c1205tr
noncomputable def c1205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1205t⟩
theorem c1205tl_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tl.values = true := by
  decide +kernel
theorem c1205tr_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205tr.values = true := by
  decide +kernel
theorem c1205t_closed : every (GhostNGram.checkLocal c1205M c1205S 1) c1205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1205tl c1205tr (by decide +kernel) c1205tl_closed c1205tr_closed
noncomputable def c1205 : VerifiedNonhalting4 := ⟨c1205M,
  GhostNGram.check_neverHalts c1205M c1205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1205t_closed)⟩
noncomputable def c1206M : Machine 4 := unpackMachine4 822251217
noncomputable def c1206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf30cc833e30343c13f04f0d03070f0cfc333000c303003c0cc1
noncomputable def c1206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1206t⟩
theorem c1206t_closed : every (GhostNGram.checkLocal c1206M c1206S 1) c1206t.values = true := by
  decide +kernel
noncomputable def c1206 : VerifiedNonhalting4 := ⟨c1206M,
  GhostNGram.check_neverHalts c1206M c1206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1206t_closed)⟩
noncomputable def c1207M : Machine 4 := unpackMachine4 825451217
noncomputable def c1207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccf0d3f04c0d0ccb3f0030733000c3030c3c0cc1
noncomputable def c1207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1207t⟩
theorem c1207t_closed : every (GhostNGram.checkLocal c1207M c1207S 1) c1207t.values = true := by
  decide +kernel
noncomputable def c1207 : VerifiedNonhalting4 := ⟨c1207M,
  GhostNGram.check_neverHalts c1207M c1207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1207t_closed)⟩
noncomputable def c1208M : Machine 4 := unpackMachine4 828651257
noncomputable def c1208tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x133a35ad6c0a5b0d6b5b0296c006d6c04ce836b5b0296c0dad6c04ce836b5ae133a35ad6b80000000060009a00036904ce801b5ae133a006d6c0
noncomputable def c1208tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x99b5b0a2d4d2c01b5d040998daea2d0266d6ba8b40998db0a2d00120192874004b61ba1d0268d6c2db009a361bb6c0000000c804004c37ba1d
noncomputable def c1208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41353415532) c1208tll c1208tlr
noncomputable def c1208trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x361b38200010dece0934b0db0c6d4d2cd6c31b400000643820266d6b614534b0dad8614d2cd6b5d04004806d851026636b614534b35ad861
noncomputable def c1208trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x12d82e74c00043674830001bd9d20c004b5cb9d30268d6b976809a35b05da0000d86f698004b5b0dce026836b97680000c87483
noncomputable def c1208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 14355878) c1208trl c1208trr
noncomputable def c1208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325817059137) c1208tl c1208tr
noncomputable def c1208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x86f6d86dad80db06b5c36b9ad68dad00da01900018000), (unpackWindows 5 3 5 0x2696026804cc0048000), c1208t⟩
theorem c1208tll_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tll.values = true := by
  decide +kernel
theorem c1208tlr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tlr.values = true := by
  decide +kernel
theorem c1208tl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41353415532) c1208tll c1208tlr (by decide +kernel) c1208tll_closed c1208tlr_closed
theorem c1208trl_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trl.values = true := by
  decide +kernel
theorem c1208trr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208trr.values = true := by
  decide +kernel
theorem c1208tr_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 14355878) c1208trl c1208trr (by decide +kernel) c1208trl_closed c1208trr_closed
theorem c1208t_closed : every (GhostNGram.checkLocal c1208M c1208S 2) c1208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325817059137) c1208tl c1208tr (by decide +kernel) c1208tl_closed c1208tr_closed
noncomputable def c1208 : VerifiedNonhalting4 := ⟨c1208M,
  GhostNGram.check_neverHalts c1208M c1208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1208t_closed)⟩
noncomputable def c1209M : Machine 4 := unpackMachine4 828651297
noncomputable def c1209tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc80409c0e34d74629200008071a980002014df000135d277c0004d7400000000603536000050c0270000e242f7c0004d74
noncomputable def c1209tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11a74e0b1a98003645001201c698400000643824dee02770f677b809dc3d00131a7707409b809dc3dd4ee02770f6f7b809dc3d
noncomputable def c1209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208372253) c1209tll c1209tlr
noncomputable def c1209trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x321d20e77c009d7eabdf00275faa6c50000483be340013b3809c009d7ea000038d3a9b536009d7aa4e340013b3937c009d7ea
noncomputable def c1209trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7b93afbe3d4ee4ebef8d37b93afbe39dee4ebef8c00493afbe3be34000264f1a993afbb34e3401c674c09b93afbe3
noncomputable def c1209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87716995) c1209trl c1209trr
noncomputable def c1209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2664221920934) c1209tl c1209tr
noncomputable def c1209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8d3a027471a007100c800100018000), (unpackWindows 16 3 5 0xbe349c6af7c4ef84df004e2f7bcef74defa9dc09be353d4d936280048000), c1209t⟩
theorem c1209tll_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tll.values = true := by
  decide +kernel
theorem c1209tlr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tlr.values = true := by
  decide +kernel
theorem c1209tl_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208372253) c1209tll c1209tlr (by decide +kernel) c1209tll_closed c1209tlr_closed
theorem c1209trl_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209trl.values = true := by
  decide +kernel
theorem c1209trr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209trr.values = true := by
  decide +kernel
theorem c1209tr_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87716995) c1209trl c1209trr (by decide +kernel) c1209trl_closed c1209trr_closed
theorem c1209t_closed : every (GhostNGram.checkLocal c1209M c1209S 2) c1209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2664221920934) c1209tl c1209tr (by decide +kernel) c1209tl_closed c1209tr_closed
noncomputable def c1209 : VerifiedNonhalting4 := ⟨c1209M,
  GhostNGram.check_neverHalts c1209M c1209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1209t_closed)⟩
noncomputable def c1210M : Machine 4 := unpackMachine4 828651337
noncomputable def c1210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cccf3030c003300ccc30f30c3c0c3000c3030ccc33f0
noncomputable def c1210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30cc80f20cf80cd3334c0d3304fc13c34fcd
noncomputable def c1210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1210tl c1210tr
noncomputable def c1210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1210t⟩
theorem c1210tl_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tl.values = true := by
  decide +kernel
theorem c1210tr_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210tr.values = true := by
  decide +kernel
theorem c1210t_closed : every (GhostNGram.checkLocal c1210M c1210S 1) c1210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1210tl c1210tr (by decide +kernel) c1210tl_closed c1210tr_closed
noncomputable def c1210 : VerifiedNonhalting4 := ⟨c1210M,
  GhostNGram.check_neverHalts c1210M c1210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1210t_closed)⟩
noncomputable def c1211M : Machine 4 := unpackMachine4 828651357
noncomputable def c1211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c040c1c3333cc30073f0c03333000c3030c3c330c
noncomputable def c1211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcc0f200f833e3334fcd3f04c0d3c34332
noncomputable def c1211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1211tl c1211tr
noncomputable def c1211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1211t⟩
theorem c1211tl_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tl.values = true := by
  decide +kernel
theorem c1211tr_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211tr.values = true := by
  decide +kernel
theorem c1211t_closed : every (GhostNGram.checkLocal c1211M c1211S 1) c1211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1211tl c1211tr (by decide +kernel) c1211tl_closed c1211tr_closed
noncomputable def c1211 : VerifiedNonhalting4 := ⟨c1211M,
  GhostNGram.check_neverHalts c1211M c1211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1211t_closed)⟩
noncomputable def c1212M : Machine 4 := unpackMachine4 828651397
noncomputable def c1212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc13307cc1fc073ccf0040c1cc333f0c03333000c3030c3c30cc
noncomputable def c1212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccc0f303f833e3cf8c330fc833203c8ccd3034f0d3f34c3e
noncomputable def c1212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c1212tl c1212tr
noncomputable def c1212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1212t⟩
theorem c1212tl_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tl.values = true := by
  decide +kernel
theorem c1212tr_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212tr.values = true := by
  decide +kernel
theorem c1212t_closed : every (GhostNGram.checkLocal c1212M c1212S 1) c1212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c1212tl c1212tr (by decide +kernel) c1212tl_closed c1212tr_closed
noncomputable def c1212 : VerifiedNonhalting4 := ⟨c1212M,
  GhostNGram.check_neverHalts c1212M c1212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1212t_closed)⟩
noncomputable def c1213M : Machine 4 := unpackMachine4 828651437
noncomputable def c1213tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x132a806f7c0026437c2b724c580035bc6318000163009900037904c9801bd6f18b5800058c5ad800016316c58000180000000006016b58000180631600006016c6000058c
noncomputable def c1213tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xc8748300010b9d20c0003e17382026437bd9540000064382000037c2e996c6000362d6318000d8b58b5800362d00120192474004be1791d5ad8000d8b4004806f849
noncomputable def c1213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1213tl c1213tr
noncomputable def c1213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1f0b8df000de01900018000), (unpackWindows 9 3 5 0x1324c98c6316c62d6c9316c5ac0048000), c1213t⟩
theorem c1213tl_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tl.values = true := by
  decide +kernel
theorem c1213tr_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213tr.values = true := by
  decide +kernel
theorem c1213t_closed : every (GhostNGram.checkLocal c1213M c1213S 2) c1213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1213tl c1213tr (by decide +kernel) c1213tl_closed c1213tr_closed
noncomputable def c1213 : VerifiedNonhalting4 := ⟨c1213M,
  GhostNGram.check_neverHalts c1213M c1213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1213t_closed)⟩
noncomputable def c1214M : Machine 4 := unpackMachine4 828651537
noncomputable def c1214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff33fc03f303cccf30fccfc0cf00fc333000c3030c3c0ff0
noncomputable def c1214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcc0f23f343320cf8f0d3334fc133043c130343cd
noncomputable def c1214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1214tl c1214tr
noncomputable def c1214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1214t⟩
theorem c1214tl_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tl.values = true := by
  decide +kernel
theorem c1214tr_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214tr.values = true := by
  decide +kernel
theorem c1214t_closed : every (GhostNGram.checkLocal c1214M c1214S 1) c1214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1214tl c1214tr (by decide +kernel) c1214tl_closed c1214tr_closed
noncomputable def c1214 : VerifiedNonhalting4 := ⟨c1214M,
  GhostNGram.check_neverHalts c1214M c1214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1214t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
