import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c4147M : Machine 4 := unpackMachine4 16542567477
noncomputable def c4147tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f13c3c4f031fc0c400f1fc3f3f3fc000c03f3c0c3f3fffc
noncomputable def c4147tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff23c0380cf200fc8f3f20ffc4fff10cfc4f3f1fcfc7fff1
noncomputable def c4147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c4147tll c4147tlr
noncomputable def c4147trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcefff3bf3ce03f383fce00f3833ce0c338f0cefc338f3ce
noncomputable def c4147trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff33f03cfc3f3f00cfc333f0c0fcf03ffc0fcf33f
noncomputable def c4147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c4147trl c4147trr
noncomputable def c4147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c4147tl c4147tr
noncomputable def c4147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c4147t⟩
theorem c4147tll_closed : every (GhostNGram.checkLocal c4147M c4147S 2) c4147tll.values = true := by
  decide +kernel
theorem c4147tlr_closed : every (GhostNGram.checkLocal c4147M c4147S 2) c4147tlr.values = true := by
  decide +kernel
theorem c4147tl_closed : every (GhostNGram.checkLocal c4147M c4147S 2) c4147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c4147tll c4147tlr (by decide +kernel) c4147tll_closed c4147tlr_closed
theorem c4147trl_closed : every (GhostNGram.checkLocal c4147M c4147S 2) c4147trl.values = true := by
  decide +kernel
theorem c4147trr_closed : every (GhostNGram.checkLocal c4147M c4147S 2) c4147trr.values = true := by
  decide +kernel
theorem c4147tr_closed : every (GhostNGram.checkLocal c4147M c4147S 2) c4147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c4147trl c4147trr (by decide +kernel) c4147trl_closed c4147trr_closed
theorem c4147t_closed : every (GhostNGram.checkLocal c4147M c4147S 2) c4147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c4147tl c4147tr (by decide +kernel) c4147tl_closed c4147tr_closed
noncomputable def c4147 : VerifiedNonhalting4 := ⟨c4147M,
  GhostNGram.check_neverHalts c4147M c4147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4147t_closed)⟩
noncomputable def c4148M : Machine 4 := unpackMachine4 16606567477
noncomputable def c4148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbc0ef3c4ff1ffc7f3103c4ffc00c0cfcf0c4cf1
noncomputable def c4148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfc0f30fccc3f3f3bfce333bcce0f38333
noncomputable def c4148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c4148tl c4148tr
noncomputable def c4148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4148t⟩
theorem c4148tl_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tl.values = true := by
  decide +kernel
theorem c4148tr_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148tr.values = true := by
  decide +kernel
theorem c4148t_closed : every (GhostNGram.checkLocal c4148M c4148S 1) c4148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c4148tl c4148tr (by decide +kernel) c4148tl_closed c4148tr_closed
noncomputable def c4148 : VerifiedNonhalting4 := ⟨c4148M,
  GhostNGram.check_neverHalts c4148M c4148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4148t_closed)⟩
noncomputable def c4149M : Machine 4 := unpackMachine4 16670615477
noncomputable def c4149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3c33f033c00c3c30f0f0f3c
noncomputable def c4149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc0e30ffcf2f337c3233c83f2
noncomputable def c4149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4149tl c4149tr
noncomputable def c4149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4149t⟩
theorem c4149tl_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149tl.values = true := by
  decide +kernel
theorem c4149tr_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149tr.values = true := by
  decide +kernel
theorem c4149t_closed : every (GhostNGram.checkLocal c4149M c4149S 1) c4149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4149tl c4149tr (by decide +kernel) c4149tl_closed c4149tr_closed
noncomputable def c4149 : VerifiedNonhalting4 := ⟨c4149M,
  GhostNGram.check_neverHalts c4149M c4149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4149t_closed)⟩
noncomputable def c4150M : Machine 4 := unpackMachine4 16670623477
noncomputable def c4150tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c4150tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0034c0df034031f3f0ffcfff00f1
noncomputable def c4150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c4150tll c4150tlr
noncomputable def c4150trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0cbf3203c8fcdfc34ccdf337fcd
noncomputable def c4150trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cffcceffcbc0efc3bfce
noncomputable def c4150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4150trl c4150trr
noncomputable def c4150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c4150tl c4150tr
noncomputable def c4150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4150t⟩
theorem c4150tll_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150tll.values = true := by
  decide +kernel
theorem c4150tlr_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150tlr.values = true := by
  decide +kernel
theorem c4150tl_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c4150tll c4150tlr (by decide +kernel) c4150tll_closed c4150tlr_closed
theorem c4150trl_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150trl.values = true := by
  decide +kernel
theorem c4150trr_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150trr.values = true := by
  decide +kernel
theorem c4150tr_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4150trl c4150trr (by decide +kernel) c4150trl_closed c4150trr_closed
theorem c4150t_closed : every (GhostNGram.checkLocal c4150M c4150S 1) c4150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c4150tl c4150tr (by decide +kernel) c4150tl_closed c4150tr_closed
noncomputable def c4150 : VerifiedNonhalting4 := ⟨c4150M,
  GhostNGram.check_neverHalts c4150M c4150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4150t_closed)⟩
noncomputable def c4151M : Machine 4 := unpackMachine4 16670639477
noncomputable def c4151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ccdf334cfc00c3c30f0f00f1
noncomputable def c4151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3c83f2f03bc3f
noncomputable def c4151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4151tl c4151tr
noncomputable def c4151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4151t⟩
theorem c4151tl_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151tl.values = true := by
  decide +kernel
theorem c4151tr_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151tr.values = true := by
  decide +kernel
theorem c4151t_closed : every (GhostNGram.checkLocal c4151M c4151S 1) c4151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4151tl c4151tr (by decide +kernel) c4151tl_closed c4151tr_closed
noncomputable def c4151 : VerifiedNonhalting4 := ⟨c4151M,
  GhostNGram.check_neverHalts c4151M c4151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4151t_closed)⟩
noncomputable def c4152M : Machine 4 := unpackMachine4 16670663477
noncomputable def c4152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfd33f3c3100c3c30f0f00f1
noncomputable def c4152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f333bccef3c83f2f038c3f
noncomputable def c4152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4152tl c4152tr
noncomputable def c4152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4152t⟩
theorem c4152tl_closed : every (GhostNGram.checkLocal c4152M c4152S 1) c4152tl.values = true := by
  decide +kernel
theorem c4152tr_closed : every (GhostNGram.checkLocal c4152M c4152S 1) c4152tr.values = true := by
  decide +kernel
theorem c4152t_closed : every (GhostNGram.checkLocal c4152M c4152S 1) c4152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4152tl c4152tr (by decide +kernel) c4152tl_closed c4152tr_closed
noncomputable def c4152 : VerifiedNonhalting4 := ⟨c4152M,
  GhostNGram.check_neverHalts c4152M c4152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4152t_closed)⟩
noncomputable def c4153M : Machine 4 := unpackMachine4 16670695477
noncomputable def c4153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0cbffc03c4cfd33f03fc00c3c30f0f0ffc
noncomputable def c4153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f333bccef3c83f2f038c3f
noncomputable def c4153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4153tl c4153tr
noncomputable def c4153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4153t⟩
theorem c4153tl_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153tl.values = true := by
  decide +kernel
theorem c4153tr_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153tr.values = true := by
  decide +kernel
theorem c4153t_closed : every (GhostNGram.checkLocal c4153M c4153S 1) c4153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4153tl c4153tr (by decide +kernel) c4153tl_closed c4153tr_closed
noncomputable def c4153 : VerifiedNonhalting4 := ⟨c4153M,
  GhostNGram.check_neverHalts c4153M c4153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4153t_closed)⟩
noncomputable def c4154M : Machine 4 := unpackMachine4 16670703477
noncomputable def c4154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03c43f133f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c4154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3fff38c3ff0ffff2f03bcf2fff7c320fcbcce
noncomputable def c4154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4154tl c4154tr
noncomputable def c4154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4154t⟩
theorem c4154tl_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154tl.values = true := by
  decide +kernel
theorem c4154tr_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154tr.values = true := by
  decide +kernel
theorem c4154t_closed : every (GhostNGram.checkLocal c4154M c4154S 1) c4154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4154tl c4154tr (by decide +kernel) c4154tl_closed c4154tr_closed
noncomputable def c4154 : VerifiedNonhalting4 := ⟨c4154M,
  GhostNGram.check_neverHalts c4154M c4154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4154t_closed)⟩
noncomputable def c4155M : Machine 4 := unpackMachine4 16670711477
noncomputable def c4155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f23cfcbf032fc3f4f03200fcbf0fc003c430fc000c3f0303c3f0f0fd
noncomputable def c4155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcffff3ffc0fc0f3f0fcfff3ce0c0fc33ce3c03bf00e3cf38f03f
noncomputable def c4155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c4155tl c4155tr
noncomputable def c4155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4155t⟩
theorem c4155tl_closed : every (GhostNGram.checkLocal c4155M c4155S 2) c4155tl.values = true := by
  decide +kernel
theorem c4155tr_closed : every (GhostNGram.checkLocal c4155M c4155S 2) c4155tr.values = true := by
  decide +kernel
theorem c4155t_closed : every (GhostNGram.checkLocal c4155M c4155S 2) c4155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c4155tl c4155tr (by decide +kernel) c4155tl_closed c4155tr_closed
noncomputable def c4155 : VerifiedNonhalting4 := ⟨c4155M,
  GhostNGram.check_neverHalts c4155M c4155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4155t_closed)⟩
noncomputable def c4156M : Machine 4 := unpackMachine4 16670719477
noncomputable def c4156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fcbcfdf0c8cf233f00f100c3c30f0f0cfd
noncomputable def c4156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcffff0fc33f333bcce30fcf3f
noncomputable def c4156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c4156tl c4156tr
noncomputable def c4156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4156t⟩
theorem c4156tl_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156tl.values = true := by
  decide +kernel
theorem c4156tr_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156tr.values = true := by
  decide +kernel
theorem c4156t_closed : every (GhostNGram.checkLocal c4156M c4156S 1) c4156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c4156tl c4156tr (by decide +kernel) c4156tl_closed c4156tr_closed
noncomputable def c4156 : VerifiedNonhalting4 := ⟨c4156M,
  GhostNGram.check_neverHalts c4156M c4156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4156t_closed)⟩
noncomputable def c4157M : Machine 4 := unpackMachine4 18014567477
noncomputable def c4157tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28da0ef37dc04683bcdf7011a00037dc000e3bcdf70eda0ef37dc000e000de50eda00037dc00000000600eda0000180a36800006028da00037dc
noncomputable def c4157tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x47179de7a00045e779e83b7179de7a28dc5e779e83b7001de7a28dc00779e83b693bcdf728da4ef37dc04693bcdf7011c00779e8
noncomputable def c4157tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022310364) c4157tlll c4157tllr
noncomputable def c4157tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6d1b3bcef863468ef3be100223bcef84076cef3be18d1a000ef440768ef3be100013bcee840768003bd16d1a000ef45b468ef3be1
noncomputable def c4157tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x46801df4d80038077d363b6801df4da8da0077d3601de0001439b47800050e00233bcef840000065382000179dce0a347800050e
noncomputable def c4157tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2424189172705) c4157tlrl c4157tlrr
noncomputable def c4157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4157tll c4157tlr
noncomputable def c4157trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2347de7754e00013be900e347807754e01df79dd539b47de7754e000179df518077807754e3b6979df4da8da5e77d36046979df4d9b47807754e
noncomputable def c4157trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d1b79de8ae3468077a2b01db79de8adb46de77a2b8d1a00028ac0768077a2b00013bea27c0768000a2b6d1a00028adb468077a2b
noncomputable def c4157trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15706271) c4157trll c4157trlr
noncomputable def c4157trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3693ba9afc11a0eea6bf000f3ba9afceda4eea6bf000e3ba9afceda0eea6bf3b680029afe8da000a6bf04680029afe8da0eea6bf
noncomputable def c4157trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2379de9ae346cefac5300233beb14c0088077a6b00223beb14c076cefac5301da3beb14db468efac538d1a3beb14db46cefac53
noncomputable def c4157trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75781547711) c4157trrl c4157trrr
noncomputable def c4157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939566783) c4157trl c4157trr
noncomputable def c4157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038581046) c4157tl c4157tr
noncomputable def c4157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f3b80779de63bcc0018000), (unpackWindows 9 3 5 0x234a36876d0008c68d6d1a03b40038000), c4157t⟩
theorem c4157tlll_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157tlll.values = true := by
  decide +kernel
theorem c4157tllr_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157tllr.values = true := by
  decide +kernel
theorem c4157tll_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022310364) c4157tlll c4157tllr (by decide +kernel) c4157tlll_closed c4157tllr_closed
theorem c4157tlrl_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157tlrl.values = true := by
  decide +kernel
theorem c4157tlrr_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157tlrr.values = true := by
  decide +kernel
theorem c4157tlr_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2424189172705) c4157tlrl c4157tlrr (by decide +kernel) c4157tlrl_closed c4157tlrr_closed
theorem c4157tl_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4157tll c4157tlr (by decide +kernel) c4157tll_closed c4157tlr_closed
theorem c4157trll_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157trll.values = true := by
  decide +kernel
theorem c4157trlr_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157trlr.values = true := by
  decide +kernel
theorem c4157trl_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15706271) c4157trll c4157trlr (by decide +kernel) c4157trll_closed c4157trlr_closed
theorem c4157trrl_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157trrl.values = true := by
  decide +kernel
theorem c4157trrr_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157trrr.values = true := by
  decide +kernel
theorem c4157trr_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75781547711) c4157trrl c4157trrr (by decide +kernel) c4157trrl_closed c4157trrr_closed
theorem c4157tr_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939566783) c4157trl c4157trr (by decide +kernel) c4157trl_closed c4157trr_closed
theorem c4157t_closed : every (GhostNGram.checkLocal c4157M c4157S 2) c4157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038581046) c4157tl c4157tr (by decide +kernel) c4157tl_closed c4157tr_closed
noncomputable def c4157 : VerifiedNonhalting4 := ⟨c4157M,
  GhostNGram.check_neverHalts c4157M c4157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4157t_closed)⟩
noncomputable def c4158M : Machine 4 := unpackMachine4 18206567477
noncomputable def c4158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f000fff2f03b003cfcb0f10fcbcfc00c0cfc03c4ff2
noncomputable def c4158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4158t⟩
theorem c4158t_closed : every (GhostNGram.checkLocal c4158M c4158S 1) c4158t.values = true := by
  decide +kernel
noncomputable def c4158 : VerifiedNonhalting4 := ⟨c4158M,
  GhostNGram.check_neverHalts c4158M c4158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4158t_closed)⟩
noncomputable def c4159M : Machine 4 := unpackMachine4 18526567477
noncomputable def c4159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff03bc0303c403033f03f2
noncomputable def c4159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4159t⟩
theorem c4159t_closed : every (GhostNGram.checkLocal c4159M c4159S 1) c4159t.values = true := by
  decide +kernel
noncomputable def c4159 : VerifiedNonhalting4 := ⟨c4159M,
  GhostNGram.check_neverHalts c4159M c4159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4159t_closed)⟩
noncomputable def c4160M : Machine 4 := unpackMachine4 18846567477
noncomputable def c4160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fc3f200c0cfc03c7c0e
noncomputable def c4160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4160t⟩
theorem c4160t_closed : every (GhostNGram.checkLocal c4160M c4160S 1) c4160t.values = true := by
  decide +kernel
noncomputable def c4160 : VerifiedNonhalting4 := ⟨c4160M,
  GhostNGram.check_neverHalts c4160M c4160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4160t_closed)⟩
noncomputable def c4161M : Machine 4 := unpackMachine4 18974567477
noncomputable def c4161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3ff03bc3303c403033f03f2
noncomputable def c4161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4161t⟩
theorem c4161t_closed : every (GhostNGram.checkLocal c4161M c4161S 1) c4161t.values = true := by
  decide +kernel
noncomputable def c4161 : VerifiedNonhalting4 := ⟨c4161M,
  GhostNGram.check_neverHalts c4161M c4161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4161t_closed)⟩
noncomputable def c4162M : Machine 4 := unpackMachine4 19102567477
noncomputable def c4162tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f23ffc800f1033c803f2fc3f3f3fc000c03f3c0c3f3fffc
noncomputable def c4162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce3ff38f3cefcf380fcefc33803cefc03830ce3c33833ce
noncomputable def c4162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c4162tll c4162tlr
noncomputable def c4162trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff33ffcc33f33cfcff3f30c3ccf0f33c0cff03303ccff0f3
noncomputable def c4162trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff33f03cfc3f3f00cfc333f0c0fcf03ffc0fcf33f
noncomputable def c4162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c4162trl c4162trr
noncomputable def c4162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c4162tl c4162tr
noncomputable def c4162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c4162t⟩
theorem c4162tll_closed : every (GhostNGram.checkLocal c4162M c4162S 2) c4162tll.values = true := by
  decide +kernel
theorem c4162tlr_closed : every (GhostNGram.checkLocal c4162M c4162S 2) c4162tlr.values = true := by
  decide +kernel
theorem c4162tl_closed : every (GhostNGram.checkLocal c4162M c4162S 2) c4162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c4162tll c4162tlr (by decide +kernel) c4162tll_closed c4162tlr_closed
theorem c4162trl_closed : every (GhostNGram.checkLocal c4162M c4162S 2) c4162trl.values = true := by
  decide +kernel
theorem c4162trr_closed : every (GhostNGram.checkLocal c4162M c4162S 2) c4162trr.values = true := by
  decide +kernel
theorem c4162tr_closed : every (GhostNGram.checkLocal c4162M c4162S 2) c4162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c4162trl c4162trr (by decide +kernel) c4162trl_closed c4162trr_closed
theorem c4162t_closed : every (GhostNGram.checkLocal c4162M c4162S 2) c4162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c4162tl c4162tr (by decide +kernel) c4162tl_closed c4162tr_closed
noncomputable def c4162 : VerifiedNonhalting4 := ⟨c4162M,
  GhostNGram.check_neverHalts c4162M c4162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4162t_closed)⟩
noncomputable def c4163M : Machine 4 := unpackMachine4 19166567477
noncomputable def c4163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff0fcbc0e00c0cfc03c7c33
noncomputable def c4163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4163t⟩
theorem c4163t_closed : every (GhostNGram.checkLocal c4163M c4163S 1) c4163t.values = true := by
  decide +kernel
noncomputable def c4163 : VerifiedNonhalting4 := ⟨c4163M,
  GhostNGram.check_neverHalts c4163M c4163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4163t_closed)⟩
noncomputable def c4164M : Machine 4 := unpackMachine4 20510567477
noncomputable def c4164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f10fc4cfc00c00f003f0ffc
noncomputable def c4164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30ffccef038f0efc3bfce
noncomputable def c4164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c4164tl c4164tr
noncomputable def c4164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4164t⟩
theorem c4164tl_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164tl.values = true := by
  decide +kernel
theorem c4164tr_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164tr.values = true := by
  decide +kernel
theorem c4164t_closed : every (GhostNGram.checkLocal c4164M c4164S 1) c4164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c4164tl c4164tr (by decide +kernel) c4164tl_closed c4164tr_closed
noncomputable def c4164 : VerifiedNonhalting4 := ⟨c4164M,
  GhostNGram.check_neverHalts c4164M c4164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4164t_closed)⟩
noncomputable def c4165M : Machine 4 := unpackMachine4 21790575477
noncomputable def c4165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cdc0f0cfc00c3c3000f3cfc
noncomputable def c4165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcbc0e30ff3f2f334c320fc8ff2
noncomputable def c4165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4165tl c4165tr
noncomputable def c4165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4165t⟩
theorem c4165tl_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165tl.values = true := by
  decide +kernel
theorem c4165tr_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165tr.values = true := by
  decide +kernel
theorem c4165t_closed : every (GhostNGram.checkLocal c4165M c4165S 1) c4165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4165tl c4165tr (by decide +kernel) c4165tl_closed c4165tr_closed
noncomputable def c4165 : VerifiedNonhalting4 := ⟨c4165M,
  GhostNGram.check_neverHalts c4165M c4165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4165t_closed)⟩
noncomputable def c4166M : Machine 4 := unpackMachine4 21790583477
noncomputable def c4166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cdc3c400dc037cfc00c4c3c00c3c3033f00f1
noncomputable def c4166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcff2ffcbc0ec3c83f2f337c3203cb3f2
noncomputable def c4166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4166tl c4166tr
noncomputable def c4166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4166t⟩
theorem c4166tl_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166tl.values = true := by
  decide +kernel
theorem c4166tr_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166tr.values = true := by
  decide +kernel
theorem c4166t_closed : every (GhostNGram.checkLocal c4166M c4166S 1) c4166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4166tl c4166tr (by decide +kernel) c4166tl_closed c4166tr_closed
noncomputable def c4166 : VerifiedNonhalting4 := ⟨c4166M,
  GhostNGram.check_neverHalts c4166M c4166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4166t_closed)⟩
noncomputable def c4167M : Machine 4 := unpackMachine4 21790599477
noncomputable def c4167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ffc0e00fc0cd00c0cfc03c43f2
noncomputable def c4167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4167t⟩
theorem c4167t_closed : every (GhostNGram.checkLocal c4167M c4167S 1) c4167t.values = true := by
  decide +kernel
noncomputable def c4167 : VerifiedNonhalting4 := ⟨c4167M,
  GhostNGram.check_neverHalts c4167M c4167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4167t_closed)⟩
noncomputable def c4168M : Machine 4 := unpackMachine4 21790615477
noncomputable def c4168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0fcbc0efc380f100c033033f00cd
noncomputable def c4168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4168t⟩
theorem c4168t_closed : every (GhostNGram.checkLocal c4168M c4168S 1) c4168t.values = true := by
  decide +kernel
noncomputable def c4168 : VerifiedNonhalting4 := ⟨c4168M,
  GhostNGram.check_neverHalts c4168M c4168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4168t_closed)⟩
noncomputable def c4169M : Machine 4 := unpackMachine4 21790623477
noncomputable def c4169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c4169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0034c0df0343313ff3ffc00c40f1
noncomputable def c4169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c4169tll c4169tlr
noncomputable def c4169trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbc32fcc80f2f334fcdfc340cd3337fcd
noncomputable def c4169trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f30ffc3f3cffcceffcbc0efc3bfce
noncomputable def c4169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4169trl c4169trr
noncomputable def c4169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c4169tl c4169tr
noncomputable def c4169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4169t⟩
theorem c4169tll_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169tll.values = true := by
  decide +kernel
theorem c4169tlr_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169tlr.values = true := by
  decide +kernel
theorem c4169tl_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c4169tll c4169tlr (by decide +kernel) c4169tll_closed c4169tlr_closed
theorem c4169trl_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169trl.values = true := by
  decide +kernel
theorem c4169trr_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169trr.values = true := by
  decide +kernel
theorem c4169tr_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4169trl c4169trr (by decide +kernel) c4169trl_closed c4169trr_closed
theorem c4169t_closed : every (GhostNGram.checkLocal c4169M c4169S 1) c4169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c4169tl c4169tr (by decide +kernel) c4169tl_closed c4169tr_closed
noncomputable def c4169 : VerifiedNonhalting4 := ⟨c4169M,
  GhostNGram.check_neverHalts c4169M c4169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4169t_closed)⟩
noncomputable def c4170M : Machine 4 := unpackMachine4 21790631477
noncomputable def c4170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfffce30fff0e0fcbc0ef3383cd03c40cd33f003033c0ff03ff0332
noncomputable def c4170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4170t⟩
theorem c4170t_closed : every (GhostNGram.checkLocal c4170M c4170S 1) c4170t.values = true := by
  decide +kernel
noncomputable def c4170 : VerifiedNonhalting4 := ⟨c4170M,
  GhostNGram.check_neverHalts c4170M c4170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4170t_closed)⟩
noncomputable def c4171M : Machine 4 := unpackMachine4 21790655477
noncomputable def c4171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f0fcbcfdf0cbc0e03f4cfc03c4c3c00c3c30f0f0cfd
noncomputable def c4171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4171t⟩
theorem c4171t_closed : every (GhostNGram.checkLocal c4171M c4171S 1) c4171t.values = true := by
  decide +kernel
noncomputable def c4171 : VerifiedNonhalting4 := ⟨c4171M,
  GhostNGram.check_neverHalts c4171M c4171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4171t_closed)⟩
noncomputable def c4172M : Machine 4 := unpackMachine4 21790663477
noncomputable def c4172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf7cf1ffc4c3df0c7f3100c0cfc3ff00f1
noncomputable def c4172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfffce30fc33f333bcce0fcbc0efc38fce
noncomputable def c4172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4172tl c4172tr
noncomputable def c4172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4172t⟩
theorem c4172tl_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tl.values = true := by
  decide +kernel
theorem c4172tr_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172tr.values = true := by
  decide +kernel
theorem c4172t_closed : every (GhostNGram.checkLocal c4172M c4172S 1) c4172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4172tl c4172tr (by decide +kernel) c4172tl_closed c4172tr_closed
noncomputable def c4172 : VerifiedNonhalting4 := ⟨c4172M,
  GhostNGram.check_neverHalts c4172M c4172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4172t_closed)⟩
noncomputable def c4173M : Machine 4 := unpackMachine4 21790671477
noncomputable def c4173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f303bc0e00fc0fd00c0cfc03c43f2
noncomputable def c4173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4173t⟩
theorem c4173t_closed : every (GhostNGram.checkLocal c4173M c4173S 1) c4173t.values = true := by
  decide +kernel
noncomputable def c4173 : VerifiedNonhalting4 := ⟨c4173M,
  GhostNGram.check_neverHalts c4173M c4173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4173t_closed)⟩
noncomputable def c4174M : Machine 4 := unpackMachine4 21790679477
noncomputable def c4174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0fcbc0e03c403033f00fd
noncomputable def c4174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4174t⟩
theorem c4174t_closed : every (GhostNGram.checkLocal c4174M c4174S 1) c4174t.values = true := by
  decide +kernel
noncomputable def c4174 : VerifiedNonhalting4 := ⟨c4174M,
  GhostNGram.check_neverHalts c4174M c4174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4174t_closed)⟩
noncomputable def c4175M : Machine 4 := unpackMachine4 21790695477
noncomputable def c4175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff33bc0efc3bfce03f40f10fc4cfc00c03f03ff03f2
noncomputable def c4175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4175t⟩
theorem c4175t_closed : every (GhostNGram.checkLocal c4175M c4175S 1) c4175t.values = true := by
  decide +kernel
noncomputable def c4175 : VerifiedNonhalting4 := ⟨c4175M,
  GhostNGram.check_neverHalts c4175M c4175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4175t_closed)⟩
noncomputable def c4176M : Machine 4 := unpackMachine4 21790703477
noncomputable def c4176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cffccef03bf0eff383f103f4ffc00c0cfc03c43f2
noncomputable def c4176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4176t⟩
theorem c4176t_closed : every (GhostNGram.checkLocal c4176M c4176S 1) c4176t.values = true := by
  decide +kernel
noncomputable def c4176 : VerifiedNonhalting4 := ⟨c4176M,
  GhostNGram.check_neverHalts c4176M c4176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4176t_closed)⟩
noncomputable def c4177M : Machine 4 := unpackMachine4 21790711477
noncomputable def c4177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0fcbc0e03c403033f00fd
noncomputable def c4177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4177t⟩
theorem c4177t_closed : every (GhostNGram.checkLocal c4177M c4177S 1) c4177t.values = true := by
  decide +kernel
noncomputable def c4177 : VerifiedNonhalting4 := ⟨c4177M,
  GhostNGram.check_neverHalts c4177M c4177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4177t_closed)⟩
noncomputable def c4178M : Machine 4 := unpackMachine4 23134567477
noncomputable def c4178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc30330ffccefc380ceff383f203c43f133f003003c03f03ff3c0e
noncomputable def c4178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4178t⟩
theorem c4178t_closed : every (GhostNGram.checkLocal c4178M c4178S 1) c4178t.values = true := by
  decide +kernel
noncomputable def c4178 : VerifiedNonhalting4 := ⟨c4178M,
  GhostNGram.check_neverHalts c4178M c4178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4178t_closed)⟩
noncomputable def c4179M : Machine 4 := unpackMachine4 23198567477
noncomputable def c4179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0ce0c0c3f200c0cfc03c7c0e
noncomputable def c4179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4179t⟩
theorem c4179t_closed : every (GhostNGram.checkLocal c4179M c4179S 1) c4179t.values = true := by
  decide +kernel
noncomputable def c4179 : VerifiedNonhalting4 := ⟨c4179M,
  GhostNGram.check_neverHalts c4179M c4179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4179t_closed)⟩
noncomputable def c4180M : Machine 4 := unpackMachine4 23454567477
noncomputable def c4180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffc380ce0c0c3f200c0cfc03c7c0e
noncomputable def c4180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4180t⟩
theorem c4180t_closed : every (GhostNGram.checkLocal c4180M c4180S 1) c4180t.values = true := by
  decide +kernel
noncomputable def c4180 : VerifiedNonhalting4 := ⟨c4180M,
  GhostNGram.check_neverHalts c4180M c4180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4180t_closed)⟩
noncomputable def c4181M : Machine 4 := unpackMachine4 23646567477
noncomputable def c4181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0ce000c3030fcbc0e00c0cfc03c7f0e
noncomputable def c4181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4181t⟩
theorem c4181t_closed : every (GhostNGram.checkLocal c4181M c4181S 1) c4181t.values = true := by
  decide +kernel
noncomputable def c4181 : VerifiedNonhalting4 := ⟨c4181M,
  GhostNGram.check_neverHalts c4181M c4181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4181t_closed)⟩
noncomputable def c4182M : Machine 4 := unpackMachine4 23838567477
noncomputable def c4182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfc33330fc3ce033bcceff3bc0e3fc43f203c403033f0ffc33c7f0e
noncomputable def c4182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4182t⟩
theorem c4182t_closed : every (GhostNGram.checkLocal c4182M c4182S 1) c4182t.values = true := by
  decide +kernel
noncomputable def c4182 : VerifiedNonhalting4 := ⟨c4182M,
  GhostNGram.check_neverHalts c4182M c4182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4182t_closed)⟩
noncomputable def c4183M : Machine 4 := unpackMachine4 24094567477
noncomputable def c4183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0cccc3ff33bf0e033bfce0fc80f10fc4cfc00c00f03ff3c0e
noncomputable def c4183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4183t⟩
theorem c4183t_closed : every (GhostNGram.checkLocal c4183M c4183S 1) c4183t.values = true := by
  decide +kernel
noncomputable def c4183 : VerifiedNonhalting4 := ⟨c4183M,
  GhostNGram.check_neverHalts c4183M c4183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4183t_closed)⟩
noncomputable def c4184M : Machine 4 := unpackMachine4 24158567477
noncomputable def c4184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ffc380ce0ccc3f200c0cfc03c7c0e
noncomputable def c4184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4184t⟩
theorem c4184t_closed : every (GhostNGram.checkLocal c4184M c4184S 1) c4184t.values = true := by
  decide +kernel
noncomputable def c4184 : VerifiedNonhalting4 := ⟨c4184M,
  GhostNGram.check_neverHalts c4184M c4184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4184t_closed)⟩
noncomputable def c4185M : Machine 4 := unpackMachine4 24286567477
noncomputable def c4185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f0fccc3f0ccfcceff380f3fc383f2f038ffc00c0cfc03c40ce
noncomputable def c4185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4185t⟩
theorem c4185t_closed : every (GhostNGram.checkLocal c4185M c4185S 1) c4185t.values = true := by
  decide +kernel
noncomputable def c4185 : VerifiedNonhalting4 := ⟨c4185M,
  GhostNGram.check_neverHalts c4185M c4185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4185t_closed)⟩
noncomputable def c4186M : Machine 4 := unpackMachine4 24606567477
noncomputable def c4186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc3f200c0cfc03c7c0e
noncomputable def c4186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4186t⟩
theorem c4186t_closed : every (GhostNGram.checkLocal c4186M c4186S 1) c4186t.values = true := by
  decide +kernel
noncomputable def c4186 : VerifiedNonhalting4 := ⟨c4186M,
  GhostNGram.check_neverHalts c4186M c4186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4186t_closed)⟩
noncomputable def c4187M : Machine 4 := unpackMachine4 24734567477
noncomputable def c4187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0f0fcceff38c3ff0380f10fc8cfc00c03303ff3f0e
noncomputable def c4187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4187t⟩
theorem c4187t_closed : every (GhostNGram.checkLocal c4187M c4187S 1) c4187t.values = true := by
  decide +kernel
noncomputable def c4187 : VerifiedNonhalting4 := ⟨c4187M,
  GhostNGram.check_neverHalts c4187M c4187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4187t_closed)⟩
noncomputable def c4188M : Machine 4 := unpackMachine4 24798567477
noncomputable def c4188tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32813be6ab36b10ef9c6cdac43be76b36b10ef9814dac4000000006000038003794000ed8a1e50ef9b62dac4
noncomputable def c4188tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f3ac5b1b3601df66c6689f3a800ab367ceaa6c6cd8077a9b19a200000194e08000450538201de0001438077c5b19a2
noncomputable def c4188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56787585) c4188tll c4188tlr
noncomputable def c4188trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x362d89f0000a6c500c00045b14030000053627df3ac6d6b367cea055acd9f3ab636b367ceaab5acd9f3adad6b36
noncomputable def c4188trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xef9dad66d73be6d8d9b5cef9aad66d73be71b59b5c077dacd8cf000f66c5afc077aacd8cf01df1b3633cef981566d7
noncomputable def c4188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939566783) c4188trl c4188trr
noncomputable def c4188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2146101304118) c4188tl c4188tr
noncomputable def c4188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x5ad68dacab59b1b0156b36316c54d8dacd8d9aab35b16814d0014d8a00018000), (unpackWindows 4 3 5 0x3be603bc0038000), c4188t⟩
theorem c4188tll_closed : every (GhostNGram.checkLocal c4188M c4188S 2) c4188tll.values = true := by
  decide +kernel
theorem c4188tlr_closed : every (GhostNGram.checkLocal c4188M c4188S 2) c4188tlr.values = true := by
  decide +kernel
theorem c4188tl_closed : every (GhostNGram.checkLocal c4188M c4188S 2) c4188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56787585) c4188tll c4188tlr (by decide +kernel) c4188tll_closed c4188tlr_closed
theorem c4188trl_closed : every (GhostNGram.checkLocal c4188M c4188S 2) c4188trl.values = true := by
  decide +kernel
theorem c4188trr_closed : every (GhostNGram.checkLocal c4188M c4188S 2) c4188trr.values = true := by
  decide +kernel
theorem c4188tr_closed : every (GhostNGram.checkLocal c4188M c4188S 2) c4188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939566783) c4188trl c4188trr (by decide +kernel) c4188trl_closed c4188trr_closed
theorem c4188t_closed : every (GhostNGram.checkLocal c4188M c4188S 2) c4188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2146101304118) c4188tl c4188tr (by decide +kernel) c4188tl_closed c4188tr_closed
noncomputable def c4188 : VerifiedNonhalting4 := ⟨c4188M,
  GhostNGram.check_neverHalts c4188M c4188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4188t_closed)⟩
noncomputable def c4189M : Machine 4 := unpackMachine4 24926567477
noncomputable def c4189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f0c0ffce000c3c3fc383f2f038ffc00c0cfc03c7cce
noncomputable def c4189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4189t⟩
theorem c4189t_closed : every (GhostNGram.checkLocal c4189M c4189S 1) c4189t.values = true := by
  decide +kernel
noncomputable def c4189 : VerifiedNonhalting4 := ⟨c4189M,
  GhostNGram.check_neverHalts c4189M c4189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4189t_closed)⟩
noncomputable def c4190M : Machine 4 := unpackMachine4 25054567477
noncomputable def c4190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f330fc3f200c0cfc03c7c0e
noncomputable def c4190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4190t⟩
theorem c4190t_closed : every (GhostNGram.checkLocal c4190M c4190S 1) c4190t.values = true := by
  decide +kernel
noncomputable def c4190 : VerifiedNonhalting4 := ⟨c4190M,
  GhostNGram.check_neverHalts c4190M c4190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4190t_closed)⟩
noncomputable def c4191M : Machine 4 := unpackMachine4 25182567477
noncomputable def c4191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fc33f0fcccce03cc03f3c38c0ef0380f100c0cfc0fcbf0e
noncomputable def c4191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4191t⟩
theorem c4191t_closed : every (GhostNGram.checkLocal c4191M c4191S 1) c4191t.values = true := by
  decide +kernel
noncomputable def c4191 : VerifiedNonhalting4 := ⟨c4191M,
  GhostNGram.check_neverHalts c4191M c4191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4191t_closed)⟩
noncomputable def c4192M : Machine 4 := unpackMachine4 25246567477
noncomputable def c4192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf3f0fccc3f03ffccef03bf0e03c403033f0ffc0fcbfce
noncomputable def c4192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4192t⟩
theorem c4192t_closed : every (GhostNGram.checkLocal c4192M c4192S 1) c4192t.values = true := by
  decide +kernel
noncomputable def c4192 : VerifiedNonhalting4 := ⟨c4192M,
  GhostNGram.check_neverHalts c4192M c4192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4192t_closed)⟩
noncomputable def c4193M : Machine 4 := unpackMachine4 25374567477
noncomputable def c4193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3fff3bf0ef3383f30fc80f10fc4cfc00c03f03ff3c0e
noncomputable def c4193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4193t⟩
theorem c4193t_closed : every (GhostNGram.checkLocal c4193M c4193S 1) c4193t.values = true := by
  decide +kernel
noncomputable def c4193 : VerifiedNonhalting4 := ⟨c4193M,
  GhostNGram.check_neverHalts c4193M c4193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4193t_closed)⟩
noncomputable def c4194M : Machine 4 := unpackMachine4 25438567477
noncomputable def c4194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0fcfcceff38c3ff0383f10fc8ffc00c0cfc03c7f0e
noncomputable def c4194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4194t⟩
theorem c4194t_closed : every (GhostNGram.checkLocal c4194M c4194S 1) c4194t.values = true := by
  decide +kernel
noncomputable def c4194 : VerifiedNonhalting4 := ⟨c4194M,
  GhostNGram.check_neverHalts c4194M c4194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4194t_closed)⟩
noncomputable def c4195M : Machine 4 := unpackMachine4 25502567477
noncomputable def c4195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3f3f33bfce30fc3f2f038ffc00c0cfc03c7f0e
noncomputable def c4195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4195t⟩
theorem c4195t_closed : every (GhostNGram.checkLocal c4195M c4195S 1) c4195t.values = true := by
  decide +kernel
noncomputable def c4195 : VerifiedNonhalting4 := ⟨c4195M,
  GhostNGram.check_neverHalts c4195M c4195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4195t_closed)⟩
noncomputable def c4196M : Machine 4 := unpackMachine4 25566567477
noncomputable def c4196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3f03fc3f3f33bfce30fc3f2f038ffc00c0cfc03c7f0e
noncomputable def c4196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4196t⟩
theorem c4196t_closed : every (GhostNGram.checkLocal c4196M c4196S 1) c4196t.values = true := by
  decide +kernel
noncomputable def c4196 : VerifiedNonhalting4 := ⟨c4196M,
  GhostNGram.check_neverHalts c4196M c4196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4196t_closed)⟩
noncomputable def c4197M : Machine 4 := unpackMachine4 2596999477
noncomputable def c4197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f1c3c4cfc00c3c3030f3cfc
noncomputable def c4197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2f0f83f2f0c80f2c3cb3f2
noncomputable def c4197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4197tl c4197tr
noncomputable def c4197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4197t⟩
theorem c4197tl_closed : every (GhostNGram.checkLocal c4197M c4197S 1) c4197tl.values = true := by
  decide +kernel
theorem c4197tr_closed : every (GhostNGram.checkLocal c4197M c4197S 1) c4197tr.values = true := by
  decide +kernel
theorem c4197t_closed : every (GhostNGram.checkLocal c4197M c4197S 1) c4197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4197tl c4197tr (by decide +kernel) c4197tl_closed c4197tr_closed
noncomputable def c4197 : VerifiedNonhalting4 := ⟨c4197M,
  GhostNGram.check_neverHalts c4197M c4197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4197t_closed)⟩
noncomputable def c4198M : Machine 4 := unpackMachine4 15396999477
noncomputable def c4198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd30c40f1c3c4cfc00c3c3030f3cfc
noncomputable def c4198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff0f80fec3f8ff2f0c83f2cfcbff2
noncomputable def c4198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4198tl c4198tr
noncomputable def c4198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4198t⟩
theorem c4198tl_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198tl.values = true := by
  decide +kernel
theorem c4198tr_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198tr.values = true := by
  decide +kernel
theorem c4198t_closed : every (GhostNGram.checkLocal c4198M c4198S 1) c4198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4198tl c4198tr (by decide +kernel) c4198tl_closed c4198tr_closed
noncomputable def c4198 : VerifiedNonhalting4 := ⟨c4198M,
  GhostNGram.check_neverHalts c4198M c4198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4198t_closed)⟩
noncomputable def c4199M : Machine 4 := unpackMachine4 1317039477
noncomputable def c4199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc4ffc33f3cfcfff03f0cfc00f000c3c30c3c3c3c
noncomputable def c4199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fffe0ff8ffe0c3c3f2f0fbccdffc4ccdf0cbcfe
noncomputable def c4199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4199tl c4199tr
noncomputable def c4199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4199t⟩
theorem c4199tl_closed : every (GhostNGram.checkLocal c4199M c4199S 1) c4199tl.values = true := by
  decide +kernel
theorem c4199tr_closed : every (GhostNGram.checkLocal c4199M c4199S 1) c4199tr.values = true := by
  decide +kernel
theorem c4199t_closed : every (GhostNGram.checkLocal c4199M c4199S 1) c4199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4199tl c4199tr (by decide +kernel) c4199tl_closed c4199tr_closed
noncomputable def c4199 : VerifiedNonhalting4 := ⟨c4199M,
  GhostNGram.check_neverHalts c4199M c4199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4199t_closed)⟩
noncomputable def c4200M : Machine 4 := unpackMachine4 2597039477
noncomputable def c4200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0fffc83f23fcbc3e33340f1c3c4cfc00c3c30f3f3ccd
noncomputable def c4200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4200t⟩
theorem c4200t_closed : every (GhostNGram.checkLocal c4200M c4200S 1) c4200t.values = true := by
  decide +kernel
noncomputable def c4200 : VerifiedNonhalting4 := ⟨c4200M,
  GhostNGram.check_neverHalts c4200M c4200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4200t_closed)⟩
noncomputable def c4201M : Machine 4 := unpackMachine4 3877039477
noncomputable def c4201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0f13337ccd33f3cfc00c3c3030f00f1
noncomputable def c4201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f3fcbff2c3c83f2cfcbc3e
noncomputable def c4201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4201tl c4201tr
noncomputable def c4201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4201t⟩
theorem c4201tl_closed : every (GhostNGram.checkLocal c4201M c4201S 1) c4201tl.values = true := by
  decide +kernel
theorem c4201tr_closed : every (GhostNGram.checkLocal c4201M c4201S 1) c4201tr.values = true := by
  decide +kernel
theorem c4201t_closed : every (GhostNGram.checkLocal c4201M c4201S 1) c4201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4201tl c4201tr (by decide +kernel) c4201tl_closed c4201tr_closed
noncomputable def c4201 : VerifiedNonhalting4 := ⟨c4201M,
  GhostNGram.check_neverHalts c4201M c4201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4201t_closed)⟩
noncomputable def c4202M : Machine 4 := unpackMachine4 7717039477
noncomputable def c4202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3340f13334ffc33f3cfcfff3c3c00f0c3cf3c0030f0c3f30ffc3f3c
noncomputable def c4202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ff3fbc3efcfbffe0fcbf32f3cbc32ff34c323ccbff2
noncomputable def c4202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4202tl c4202tr
noncomputable def c4202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4202t⟩
theorem c4202tl_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202tl.values = true := by
  decide +kernel
theorem c4202tr_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202tr.values = true := by
  decide +kernel
theorem c4202t_closed : every (GhostNGram.checkLocal c4202M c4202S 1) c4202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4202tl c4202tr (by decide +kernel) c4202tl_closed c4202tr_closed
noncomputable def c4202 : VerifiedNonhalting4 := ⟨c4202M,
  GhostNGram.check_neverHalts c4202M c4202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4202t_closed)⟩
noncomputable def c4203M : Machine 4 := unpackMachine4 15397039477
noncomputable def c4203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c7cfc00c3c3033f00f1
noncomputable def c4203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffe0fcbc3e0ffbffe
noncomputable def c4203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4203tl c4203tr
noncomputable def c4203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4203t⟩
theorem c4203tl_closed : every (GhostNGram.checkLocal c4203M c4203S 1) c4203tl.values = true := by
  decide +kernel
theorem c4203tr_closed : every (GhostNGram.checkLocal c4203M c4203S 1) c4203tr.values = true := by
  decide +kernel
theorem c4203t_closed : every (GhostNGram.checkLocal c4203M c4203S 1) c4203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4203tl c4203tr (by decide +kernel) c4203tl_closed c4203tr_closed
noncomputable def c4203 : VerifiedNonhalting4 := ⟨c4203M,
  GhostNGram.check_neverHalts c4203M c4203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4203t_closed)⟩
noncomputable def c4204M : Machine 4 := unpackMachine4 16677039477
noncomputable def c4204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f0fc8cf2f3cbc3ef3340f13337c3c00c3c3033f3c32
noncomputable def c4204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4204t⟩
theorem c4204t_closed : every (GhostNGram.checkLocal c4204M c4204S 1) c4204t.values = true := by
  decide +kernel
noncomputable def c4204 : VerifiedNonhalting4 := ⟨c4204M,
  GhostNGram.check_neverHalts c4204M c4204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4204t_closed)⟩
noncomputable def c4205M : Machine 4 := unpackMachine4 20517039477
noncomputable def c4205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33340f10fc4ffc33f3cfcfff3f3cffc3c3c03c0030f0c3f30f3c00fc
noncomputable def c4205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfe3cfbf3efff8c3e0fcbff2fcc8fcdff37c32f3cbc3e
noncomputable def c4205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4205tl c4205tr
noncomputable def c4205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4205t⟩
theorem c4205tl_closed : every (GhostNGram.checkLocal c4205M c4205S 1) c4205tl.values = true := by
  decide +kernel
theorem c4205tr_closed : every (GhostNGram.checkLocal c4205M c4205S 1) c4205tr.values = true := by
  decide +kernel
theorem c4205t_closed : every (GhostNGram.checkLocal c4205M c4205S 1) c4205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4205tl c4205tr (by decide +kernel) c4205tl_closed c4205tr_closed
noncomputable def c4205 : VerifiedNonhalting4 := ⟨c4205M,
  GhostNGram.check_neverHalts c4205M c4205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4205t_closed)⟩
noncomputable def c4206M : Machine 4 := unpackMachine4 23077039477
noncomputable def c4206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3340f13334ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c4206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfe03f8cfefffbc3e0fcbff203cbfcdf0cbf32f3cbf3e
noncomputable def c4206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4206tl c4206tr
noncomputable def c4206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4206t⟩
theorem c4206tl_closed : every (GhostNGram.checkLocal c4206M c4206S 1) c4206tl.values = true := by
  decide +kernel
theorem c4206tr_closed : every (GhostNGram.checkLocal c4206M c4206S 1) c4206tr.values = true := by
  decide +kernel
theorem c4206t_closed : every (GhostNGram.checkLocal c4206M c4206S 1) c4206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4206tl c4206tr (by decide +kernel) c4206tl_closed c4206tr_closed
noncomputable def c4206 : VerifiedNonhalting4 := ⟨c4206M,
  GhostNGram.check_neverHalts c4206M c4206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4206t_closed)⟩
noncomputable def c4207M : Machine 4 := unpackMachine4 2597079477
noncomputable def c4207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc0ff3cbc3233c83f233f703103c7c3c00c3c3033f3cfd
noncomputable def c4207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4207t⟩
theorem c4207t_closed : every (GhostNGram.checkLocal c4207M c4207S 1) c4207t.values = true := by
  decide +kernel
noncomputable def c4207 : VerifiedNonhalting4 := ⟨c4207M,
  GhostNGram.check_neverHalts c4207M c4207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4207t_closed)⟩
noncomputable def c4208M : Machine 4 := unpackMachine4 15397079477
noncomputable def c4208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0fbc320fc8cfe33f7c3103c7c3c00c3c3033f3cfd
noncomputable def c4208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4208t⟩
theorem c4208t_closed : every (GhostNGram.checkLocal c4208M c4208S 1) c4208t.values = true := by
  decide +kernel
noncomputable def c4208 : VerifiedNonhalting4 := ⟨c4208M,
  GhostNGram.check_neverHalts c4208M c4208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4208t_closed)⟩
noncomputable def c4209M : Machine 4 := unpackMachine4 1317119477
noncomputable def c4209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdc3f0cfc00c3c3003f3cfc
noncomputable def c4209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cc3ecfc8ff2ffcbc3e
noncomputable def c4209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4209tl c4209tr
noncomputable def c4209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4209t⟩
theorem c4209tl_closed : every (GhostNGram.checkLocal c4209M c4209S 1) c4209tl.values = true := by
  decide +kernel
theorem c4209tr_closed : every (GhostNGram.checkLocal c4209M c4209S 1) c4209tr.values = true := by
  decide +kernel
theorem c4209t_closed : every (GhostNGram.checkLocal c4209M c4209S 1) c4209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4209tl c4209tr (by decide +kernel) c4209tl_closed c4209tr_closed
noncomputable def c4209 : VerifiedNonhalting4 := ⟨c4209M,
  GhostNGram.check_neverHalts c4209M c4209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4209t_closed)⟩
noncomputable def c4210M : Machine 4 := unpackMachine4 3877119477
noncomputable def c4210tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0f133f7cfd33f3cfc00c3c3030f00f1
noncomputable def c4210tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff0f80fecfc8ff2ffcb0fe
noncomputable def c4210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4210tl c4210tr
noncomputable def c4210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4210t⟩
theorem c4210tl_closed : every (GhostNGram.checkLocal c4210M c4210S 1) c4210tl.values = true := by
  decide +kernel
theorem c4210tr_closed : every (GhostNGram.checkLocal c4210M c4210S 1) c4210tr.values = true := by
  decide +kernel
theorem c4210t_closed : every (GhostNGram.checkLocal c4210M c4210S 1) c4210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4210tl c4210tr (by decide +kernel) c4210tl_closed c4210tr_closed
noncomputable def c4210 : VerifiedNonhalting4 := ⟨c4210M,
  GhostNGram.check_neverHalts c4210M c4210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4210t_closed)⟩
noncomputable def c4211M : Machine 4 := unpackMachine4 7717119477
noncomputable def c4211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7ffc03c7cfcfcf0cfc3ff033cffc3c3cfcc0030f0c0330f3c0f3c
noncomputable def c4211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fcfef0fbf3efff8ff2f3c83f2fcc8ffdfff7c3233cbff2
noncomputable def c4211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4211tl c4211tr
noncomputable def c4211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4211t⟩
theorem c4211tl_closed : every (GhostNGram.checkLocal c4211M c4211S 1) c4211tl.values = true := by
  decide +kernel
theorem c4211tr_closed : every (GhostNGram.checkLocal c4211M c4211S 1) c4211tr.values = true := by
  decide +kernel
theorem c4211t_closed : every (GhostNGram.checkLocal c4211M c4211S 1) c4211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4211tl c4211tr (by decide +kernel) c4211tl_closed c4211tr_closed
noncomputable def c4211 : VerifiedNonhalting4 := ⟨c4211M,
  GhostNGram.check_neverHalts c4211M c4211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4211t_closed)⟩
noncomputable def c4212M : Machine 4 := unpackMachine4 14117119477
noncomputable def c4212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff0fcbc3e0ffc0f133f4cfc00c3c30f3f3cfd
noncomputable def c4212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4212t⟩
theorem c4212t_closed : every (GhostNGram.checkLocal c4212M c4212S 1) c4212t.values = true := by
  decide +kernel
noncomputable def c4212 : VerifiedNonhalting4 := ⟨c4212M,
  GhostNGram.check_neverHalts c4212M c4212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4212t_closed)⟩
noncomputable def c4213M : Machine 4 := unpackMachine4 15397119477
noncomputable def c4213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc3f2f0f83ff03c4cfd00c3c3033f3cfd
noncomputable def c4213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4213t⟩
theorem c4213t_closed : every (GhostNGram.checkLocal c4213M c4213S 1) c4213t.values = true := by
  decide +kernel
noncomputable def c4213 : VerifiedNonhalting4 := ⟨c4213M,
  GhostNGram.check_neverHalts c4213M c4213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4213t_closed)⟩
noncomputable def c4214M : Machine 4 := unpackMachine4 16677119477
noncomputable def c4214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33f83f2f0fbcfef3f40f133f7c3c00c3c3033f3c32
noncomputable def c4214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4214t⟩
theorem c4214t_closed : every (GhostNGram.checkLocal c4214M c4214S 1) c4214t.values = true := by
  decide +kernel
noncomputable def c4214 : VerifiedNonhalting4 := ⟨c4214M,
  GhostNGram.check_neverHalts c4214M c4214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4214t_closed)⟩
noncomputable def c4215M : Machine 4 := unpackMachine4 20517119477
noncomputable def c4215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c4215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83fff0f8cfef3f7c320fcbcfe
noncomputable def c4215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4215tl c4215tr
noncomputable def c4215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4215t⟩
theorem c4215tl_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215tl.values = true := by
  decide +kernel
theorem c4215tr_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215tr.values = true := by
  decide +kernel
theorem c4215t_closed : every (GhostNGram.checkLocal c4215M c4215S 1) c4215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4215tl c4215tr (by decide +kernel) c4215tl_closed c4215tr_closed
noncomputable def c4215 : VerifiedNonhalting4 := ⟨c4215M,
  GhostNGram.check_neverHalts c4215M c4215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4215t_closed)⟩
noncomputable def c4216M : Machine 4 := unpackMachine4 23077119477
noncomputable def c4216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ffc03c4cfd33f3cfc00c3c30f0f0ffc
noncomputable def c4216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffff83ff3ffc3fe0fcbc3ef3f8ffe
noncomputable def c4216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4216tl c4216tr
noncomputable def c4216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4216t⟩
theorem c4216tl_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216tl.values = true := by
  decide +kernel
theorem c4216tr_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216tr.values = true := by
  decide +kernel
theorem c4216t_closed : every (GhostNGram.checkLocal c4216M c4216S 1) c4216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4216tl c4216tr (by decide +kernel) c4216tl_closed c4216tr_closed
noncomputable def c4216 : VerifiedNonhalting4 := ⟨c4216M,
  GhostNGram.check_neverHalts c4216M c4216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4216t_closed)⟩
noncomputable def c4217M : Machine 4 := unpackMachine4 104199477
noncomputable def c4217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300333fbcfeffcb3f23fcbc3ef0340f1c3c7cfc00c0cfcf0c43f2
noncomputable def c4217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4217t⟩
theorem c4217t_closed : every (GhostNGram.checkLocal c4217M c4217S 1) c4217t.values = true := by
  decide +kernel
noncomputable def c4217 : VerifiedNonhalting4 := ⟨c4217M,
  GhostNGram.check_neverHalts c4217M c4217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4217t_closed)⟩
noncomputable def c4218M : Machine 4 := unpackMachine4 296199477
noncomputable def c4218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcfe000fc3e3fcbff233f83f2c3c7c0df0c403033f3cfc03c73f2
noncomputable def c4218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4218t⟩
theorem c4218t_closed : every (GhostNGram.checkLocal c4218M c4218S 1) c4218t.values = true := by
  decide +kernel
noncomputable def c4218 : VerifiedNonhalting4 := ⟨c4218M,
  GhostNGram.check_neverHalts c4218M c4218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4218t_closed)⟩
noncomputable def c4219M : Machine 4 := unpackMachine4 488199477
noncomputable def c4219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfec00c0fe0fcbc3e33f80f13034c3100c0cfcf0c7c0d
noncomputable def c4219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4219t⟩
theorem c4219t_closed : every (GhostNGram.checkLocal c4219M c4219S 1) c4219t.values = true := by
  decide +kernel
noncomputable def c4219 : VerifiedNonhalting4 := ⟨c4219M,
  GhostNGram.check_neverHalts c4219M c4219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4219t_closed)⟩
noncomputable def c4220M : Machine 4 := unpackMachine4 808199477
noncomputable def c4220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c70f13034c3100c0cfcf3f3c31
noncomputable def c4220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c3f8cfef3fbc3ecfc8ff2ffc80fe
noncomputable def c4220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4220tl c4220tr
noncomputable def c4220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4220t⟩
theorem c4220tl_closed : every (GhostNGram.checkLocal c4220M c4220S 1) c4220tl.values = true := by
  decide +kernel
theorem c4220tr_closed : every (GhostNGram.checkLocal c4220M c4220S 1) c4220tr.values = true := by
  decide +kernel
theorem c4220t_closed : every (GhostNGram.checkLocal c4220M c4220S 1) c4220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4220tl c4220tr (by decide +kernel) c4220tl_closed c4220tr_closed
noncomputable def c4220 : VerifiedNonhalting4 := ⟨c4220M,
  GhostNGram.check_neverHalts c4220M c4220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4220t_closed)⟩
noncomputable def c4221M : Machine 4 := unpackMachine4 936199477
noncomputable def c4221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f1f037c3100c0cfcf3f00f1
noncomputable def c4221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cccfe3fcbff2f0fbcfe
noncomputable def c4221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4221tl c4221tr
noncomputable def c4221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4221t⟩
theorem c4221tl_closed : every (GhostNGram.checkLocal c4221M c4221S 1) c4221tl.values = true := by
  decide +kernel
theorem c4221tr_closed : every (GhostNGram.checkLocal c4221M c4221S 1) c4221tr.values = true := by
  decide +kernel
theorem c4221t_closed : every (GhostNGram.checkLocal c4221M c4221S 1) c4221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4221tl c4221tr (by decide +kernel) c4221tl_closed c4221tr_closed
noncomputable def c4221 : VerifiedNonhalting4 := ⟨c4221M,
  GhostNGram.check_neverHalts c4221M c4221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4221t_closed)⟩
noncomputable def c4222M : Machine 4 := unpackMachine4 1320239477
noncomputable def c4222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf034ff1ffc7cf103c4cf10fc4ffccfc0cfcc3c0030c0c00f00fc3c31
noncomputable def c4222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303cffefffbc0ff3fbc3e33fbfcdf334fcd0fc83fe
noncomputable def c4222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4222tl c4222tr
noncomputable def c4222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4222t⟩
theorem c4222tl_closed : every (GhostNGram.checkLocal c4222M c4222S 1) c4222tl.values = true := by
  decide +kernel
theorem c4222tr_closed : every (GhostNGram.checkLocal c4222M c4222S 1) c4222tr.values = true := by
  decide +kernel
theorem c4222t_closed : every (GhostNGram.checkLocal c4222M c4222S 1) c4222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4222tl c4222tr (by decide +kernel) c4222tl_closed c4222tr_closed
noncomputable def c4222 : VerifiedNonhalting4 := ⟨c4222M,
  GhostNGram.check_neverHalts c4222M c4222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4222t_closed)⟩
noncomputable def c4223M : Machine 4 := unpackMachine4 2600239477
noncomputable def c4223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdf0cbc0d03c70f13337cfcc0c7c3c00c3c3033f3c31
noncomputable def c4223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3fc3e33f8ff2f3c83f2ffcbcfe
noncomputable def c4223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4223tl c4223tr
noncomputable def c4223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4223t⟩
theorem c4223tl_closed : every (GhostNGram.checkLocal c4223M c4223S 1) c4223tl.values = true := by
  decide +kernel
theorem c4223tr_closed : every (GhostNGram.checkLocal c4223M c4223S 1) c4223tr.values = true := by
  decide +kernel
theorem c4223t_closed : every (GhostNGram.checkLocal c4223M c4223S 1) c4223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4223tl c4223tr (by decide +kernel) c4223tl_closed c4223tr_closed
noncomputable def c4223 : VerifiedNonhalting4 := ⟨c4223M,
  GhostNGram.check_neverHalts c4223M c4223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4223t_closed)⟩
noncomputable def c4224M : Machine 4 := unpackMachine4 7720239477
noncomputable def c4224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c4224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337c0dfc37cf1f0c7f3103c7ff1
noncomputable def c4224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4224tll c4224tlr
noncomputable def c4224trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3efcc83f2f0fbc323f37fcd30c8f32
noncomputable def c4224trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0ff3f8ffefffbc0f
noncomputable def c4224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4224trl c4224trr
noncomputable def c4224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4224tl c4224tr
noncomputable def c4224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4224t⟩
theorem c4224tll_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224tll.values = true := by
  decide +kernel
theorem c4224tlr_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224tlr.values = true := by
  decide +kernel
theorem c4224tl_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4224tll c4224tlr (by decide +kernel) c4224tll_closed c4224tlr_closed
theorem c4224trl_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224trl.values = true := by
  decide +kernel
theorem c4224trr_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224trr.values = true := by
  decide +kernel
theorem c4224tr_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4224trl c4224trr (by decide +kernel) c4224trl_closed c4224trr_closed
theorem c4224t_closed : every (GhostNGram.checkLocal c4224M c4224S 1) c4224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4224tl c4224tr (by decide +kernel) c4224tl_closed c4224tr_closed
noncomputable def c4224 : VerifiedNonhalting4 := ⟨c4224M,
  GhostNGram.check_neverHalts c4224M c4224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4224t_closed)⟩
noncomputable def c4225M : Machine 4 := unpackMachine4 15400239477
noncomputable def c4225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc3e33fbcfe03c7c0d00c0cfcf0c43f2
noncomputable def c4225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4225t⟩
theorem c4225t_closed : every (GhostNGram.checkLocal c4225M c4225S 1) c4225t.values = true := by
  decide +kernel
noncomputable def c4225 : VerifiedNonhalting4 := ⟨c4225M,
  GhostNGram.check_neverHalts c4225M c4225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4225t_closed)⟩
noncomputable def c4226M : Machine 4 := unpackMachine4 16680239477
noncomputable def c4226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0d3337ccd33f3c3100c3c30f0f00f1
noncomputable def c4226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33fbcfef3c83f2f0f8c3f
noncomputable def c4226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4226tl c4226tr
noncomputable def c4226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4226t⟩
theorem c4226tl_closed : every (GhostNGram.checkLocal c4226M c4226S 1) c4226tl.values = true := by
  decide +kernel
theorem c4226tr_closed : every (GhostNGram.checkLocal c4226M c4226S 1) c4226tr.values = true := by
  decide +kernel
theorem c4226t_closed : every (GhostNGram.checkLocal c4226M c4226S 1) c4226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4226tl c4226tr (by decide +kernel) c4226tl_closed c4226tr_closed
noncomputable def c4226 : VerifiedNonhalting4 := ⟨c4226M,
  GhostNGram.check_neverHalts c4226M c4226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4226t_closed)⟩
noncomputable def c4227M : Machine 4 := unpackMachine4 20520239477
noncomputable def c4227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33f8c3ef0fbcfef037c3103c4cfc00c00fcf3f03f2
noncomputable def c4227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4227t⟩
theorem c4227t_closed : every (GhostNGram.checkLocal c4227M c4227S 1) c4227t.values = true := by
  decide +kernel
noncomputable def c4227 : VerifiedNonhalting4 := ⟨c4227M,
  GhostNGram.check_neverHalts c4227M c4227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4227t_closed)⟩
noncomputable def c4228M : Machine 4 := unpackMachine4 21800239477
noncomputable def c4228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3340cf1ff3c7f00dfc0c400f1000c030fc0f3f3f0f1
noncomputable def c4228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccfcf3fe3c0fc033f3c0f8f33e0f337fccd00fc8f0fe
noncomputable def c4228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c4228tl c4228tr
noncomputable def c4228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c4228t⟩
theorem c4228tl_closed : every (GhostNGram.checkLocal c4228M c4228S 2) c4228tl.values = true := by
  decide +kernel
theorem c4228tr_closed : every (GhostNGram.checkLocal c4228M c4228S 2) c4228tr.values = true := by
  decide +kernel
theorem c4228t_closed : every (GhostNGram.checkLocal c4228M c4228S 2) c4228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c4228tl c4228tr (by decide +kernel) c4228tl_closed c4228tr_closed
noncomputable def c4228 : VerifiedNonhalting4 := ⟨c4228M,
  GhostNGram.check_neverHalts c4228M c4228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4228t_closed)⟩
noncomputable def c4229M : Machine 4 := unpackMachine4 23080239477
noncomputable def c4229tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfcf3f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c4229tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0d03c7cf1fff3c31fcc7ff1
noncomputable def c4229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4229tll c4229tlr
noncomputable def c4229trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3efcfbcf20fcbff2f0cbf32f334fcdff340f2
noncomputable def c4229trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ffff803f33fbcfe3ff8c3f
noncomputable def c4229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4229trl c4229trr
noncomputable def c4229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4229tl c4229tr
noncomputable def c4229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4229t⟩
theorem c4229tll_closed : every (GhostNGram.checkLocal c4229M c4229S 1) c4229tll.values = true := by
  decide +kernel
theorem c4229tlr_closed : every (GhostNGram.checkLocal c4229M c4229S 1) c4229tlr.values = true := by
  decide +kernel
theorem c4229tl_closed : every (GhostNGram.checkLocal c4229M c4229S 1) c4229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4229tll c4229tlr (by decide +kernel) c4229tll_closed c4229tlr_closed
theorem c4229trl_closed : every (GhostNGram.checkLocal c4229M c4229S 1) c4229trl.values = true := by
  decide +kernel
theorem c4229trr_closed : every (GhostNGram.checkLocal c4229M c4229S 1) c4229trr.values = true := by
  decide +kernel
theorem c4229tr_closed : every (GhostNGram.checkLocal c4229M c4229S 1) c4229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4229trl c4229trr (by decide +kernel) c4229trl_closed c4229trr_closed
theorem c4229t_closed : every (GhostNGram.checkLocal c4229M c4229S 1) c4229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4229tl c4229tr (by decide +kernel) c4229tl_closed c4229tr_closed
noncomputable def c4229 : VerifiedNonhalting4 := ⟨c4229M,
  GhostNGram.check_neverHalts c4229M c4229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4229t_closed)⟩
noncomputable def c4230M : Machine 4 := unpackMachine4 296279477
noncomputable def c4230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb0f1f0f7c3100c0cfcf3f00f1
noncomputable def c4230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00ccfe3fcbff2f0fbcfe
noncomputable def c4230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4230tl c4230tr
noncomputable def c4230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4230t⟩
theorem c4230tl_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230tl.values = true := by
  decide +kernel
theorem c4230tr_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230tr.values = true := by
  decide +kernel
theorem c4230t_closed : every (GhostNGram.checkLocal c4230M c4230S 1) c4230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4230tl c4230tr (by decide +kernel) c4230tl_closed c4230tr_closed
noncomputable def c4230 : VerifiedNonhalting4 := ⟨c4230M,
  GhostNGram.check_neverHalts c4230M c4230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4230t_closed)⟩
noncomputable def c4231M : Machine 4 := unpackMachine4 488279477
noncomputable def c4231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00c3f2f0f8cfe03c4c3d00c0cfcf0c7c3d
noncomputable def c4231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4231t⟩
theorem c4231t_closed : every (GhostNGram.checkLocal c4231M c4231S 1) c4231t.values = true := by
  decide +kernel
noncomputable def c4231 : VerifiedNonhalting4 := ⟨c4231M,
  GhostNGram.check_neverHalts c4231M c4231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4231t_closed)⟩
noncomputable def c4232M : Machine 4 := unpackMachine4 552279477
noncomputable def c4232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00cc3ef0f8cfe03c7c3d00c0cfcf0c43f2
noncomputable def c4232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4232t⟩
theorem c4232t_closed : every (GhostNGram.checkLocal c4232M c4232S 1) c4232t.values = true := by
  decide +kernel
noncomputable def c4232 : VerifiedNonhalting4 := ⟨c4232M,
  GhostNGram.check_neverHalts c4232M c4232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4232t_closed)⟩
noncomputable def c4233M : Machine 4 := unpackMachine4 808279477
noncomputable def c4233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3e33fbcfe03c7c3d00c0cfcf0c43f2
noncomputable def c4233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4233t⟩
theorem c4233t_closed : every (GhostNGram.checkLocal c4233M c4233S 1) c4233t.values = true := by
  decide +kernel
noncomputable def c4233 : VerifiedNonhalting4 := ⟨c4233M,
  GhostNGram.check_neverHalts c4233M c4233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4233t_closed)⟩
noncomputable def c4234M : Machine 4 := unpackMachine4 936279477
noncomputable def c4234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3e33fbcfe03c7c3d00c0cfcf0c43f2
noncomputable def c4234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4234t⟩
theorem c4234t_closed : every (GhostNGram.checkLocal c4234M c4234S 1) c4234t.values = true := by
  decide +kernel
noncomputable def c4234 : VerifiedNonhalting4 := ⟨c4234M,
  GhostNGram.check_neverHalts c4234M c4234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4234t_closed)⟩
noncomputable def c4235M : Machine 4 := unpackMachine4 1064279477
noncomputable def c4235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0cc3f2f0f8cfef0c40f100c0cfcf3f3c3d
noncomputable def c4235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4235t⟩
theorem c4235t_closed : every (GhostNGram.checkLocal c4235M c4235S 1) c4235t.values = true := by
  decide +kernel
noncomputable def c4235 : VerifiedNonhalting4 := ⟨c4235M,
  GhostNGram.check_neverHalts c4235M c4235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4235t_closed)⟩
noncomputable def c4236M : Machine 4 := unpackMachine4 1192279477
noncomputable def c4236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3e33fbcfe03c7c3d00c0cfcf0c43f2
noncomputable def c4236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4236t⟩
theorem c4236t_closed : every (GhostNGram.checkLocal c4236M c4236S 1) c4236t.values = true := by
  decide +kernel
noncomputable def c4236 : VerifiedNonhalting4 := ⟨c4236M,
  GhostNGram.check_neverHalts c4236M c4236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4236t_closed)⟩
noncomputable def c4237M : Machine 4 := unpackMachine4 1320319477
noncomputable def c4237tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f4c32f0f40f1c3c4cfdf3f30fc33f303c00c3c3003f3c31
noncomputable def c4237tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fc3e33fbff2cfc8ff230fbcfe
noncomputable def c4237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4237tl c4237tr
noncomputable def c4237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4237t⟩
theorem c4237tl_closed : every (GhostNGram.checkLocal c4237M c4237S 1) c4237tl.values = true := by
  decide +kernel
theorem c4237tr_closed : every (GhostNGram.checkLocal c4237M c4237S 1) c4237tr.values = true := by
  decide +kernel
theorem c4237t_closed : every (GhostNGram.checkLocal c4237M c4237S 1) c4237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4237tl c4237tr (by decide +kernel) c4237tl_closed c4237tr_closed
noncomputable def c4237 : VerifiedNonhalting4 := ⟨c4237M,
  GhostNGram.check_neverHalts c4237M c4237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4237t_closed)⟩
noncomputable def c4238M : Machine 4 := unpackMachine4 3880319477
noncomputable def c4238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff230f7c3d0fcbc3103c7cfc00c0cfc30c70f1
noncomputable def c4238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcfe033f0cf03fb0fe00fb03ef0f8cfe
noncomputable def c4238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4238tl c4238tr
noncomputable def c4238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4238t⟩
theorem c4238tl_closed : every (GhostNGram.checkLocal c4238M c4238S 1) c4238tl.values = true := by
  decide +kernel
theorem c4238tr_closed : every (GhostNGram.checkLocal c4238M c4238S 1) c4238tr.values = true := by
  decide +kernel
theorem c4238t_closed : every (GhostNGram.checkLocal c4238M c4238S 1) c4238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4238tl c4238tr (by decide +kernel) c4238tl_closed c4238tr_closed
noncomputable def c4238 : VerifiedNonhalting4 := ⟨c4238M,
  GhostNGram.check_neverHalts c4238M c4238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4238t_closed)⟩
noncomputable def c4239M : Machine 4 := unpackMachine4 7720319477
noncomputable def c4239tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf3c3c0cf0f3cfcc3cf000c3c300cc3ff0
noncomputable def c4239tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7cf1ffc7c3df0c7f31f3f0ffcfff00f1
noncomputable def c4239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c4239tll c4239tlr
noncomputable def c4239trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcbcf20fc8ff2f0cbf32f3f4ffdfff4cf2
noncomputable def c4239trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf3ffbffefcf8cfef3f8ccf
noncomputable def c4239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4239trl c4239trr
noncomputable def c4239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4239tl c4239tr
noncomputable def c4239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4239t⟩
theorem c4239tll_closed : every (GhostNGram.checkLocal c4239M c4239S 1) c4239tll.values = true := by
  decide +kernel
theorem c4239tlr_closed : every (GhostNGram.checkLocal c4239M c4239S 1) c4239tlr.values = true := by
  decide +kernel
theorem c4239tl_closed : every (GhostNGram.checkLocal c4239M c4239S 1) c4239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c4239tll c4239tlr (by decide +kernel) c4239tll_closed c4239tlr_closed
theorem c4239trl_closed : every (GhostNGram.checkLocal c4239M c4239S 1) c4239trl.values = true := by
  decide +kernel
theorem c4239trr_closed : every (GhostNGram.checkLocal c4239M c4239S 1) c4239trr.values = true := by
  decide +kernel
theorem c4239tr_closed : every (GhostNGram.checkLocal c4239M c4239S 1) c4239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4239trl c4239trr (by decide +kernel) c4239trl_closed c4239trr_closed
theorem c4239t_closed : every (GhostNGram.checkLocal c4239M c4239S 1) c4239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4239tl c4239tr (by decide +kernel) c4239tl_closed c4239tr_closed
noncomputable def c4239 : VerifiedNonhalting4 := ⟨c4239M,
  GhostNGram.check_neverHalts c4239M c4239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4239t_closed)⟩
noncomputable def c4240M : Machine 4 := unpackMachine4 14120319477
noncomputable def c4240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1f0f4cfd33f3cfc00c3c30f0f3c31
noncomputable def c4240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffcfe0fcbc3e33f8cff
noncomputable def c4240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4240tl c4240tr
noncomputable def c4240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4240t⟩
theorem c4240tl_closed : every (GhostNGram.checkLocal c4240M c4240S 1) c4240tl.values = true := by
  decide +kernel
theorem c4240tr_closed : every (GhostNGram.checkLocal c4240M c4240S 1) c4240tr.values = true := by
  decide +kernel
theorem c4240t_closed : every (GhostNGram.checkLocal c4240M c4240S 1) c4240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4240tl c4240tr (by decide +kernel) c4240tl_closed c4240tr_closed
noncomputable def c4240 : VerifiedNonhalting4 := ⟨c4240M,
  GhostNGram.check_neverHalts c4240M c4240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4240t_closed)⟩
noncomputable def c4241M : Machine 4 := unpackMachine4 15400319477
noncomputable def c4241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3e33fbcfe03c7c3d00c0cfcf0c43f2
noncomputable def c4241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4241t⟩
theorem c4241t_closed : every (GhostNGram.checkLocal c4241M c4241S 1) c4241t.values = true := by
  decide +kernel
noncomputable def c4241 : VerifiedNonhalting4 := ⟨c4241M,
  GhostNGram.check_neverHalts c4241M c4241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4241t_closed)⟩
noncomputable def c4242M : Machine 4 := unpackMachine4 16680319477
noncomputable def c4242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3e33fbcfe03c7c3d00c0cfcf0c43f2
noncomputable def c4242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4242t⟩
theorem c4242t_closed : every (GhostNGram.checkLocal c4242M c4242S 1) c4242t.values = true := by
  decide +kernel
noncomputable def c4242 : VerifiedNonhalting4 := ⟨c4242M,
  GhostNGram.check_neverHalts c4242M c4242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4242t_closed)⟩
noncomputable def c4243M : Machine 4 := unpackMachine4 20520319477
noncomputable def c4243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33f83f2f0fbcfe03c7ffcf0c43fc00c0cfc3ff3c3d
noncomputable def c4243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4243t⟩
theorem c4243t_closed : every (GhostNGram.checkLocal c4243M c4243S 1) c4243t.values = true := by
  decide +kernel
noncomputable def c4243 : VerifiedNonhalting4 := ⟨c4243M,
  GhostNGram.check_neverHalts c4243M c4243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4243t_closed)⟩
noncomputable def c4244M : Machine 4 := unpackMachine4 21800319477
noncomputable def c4244tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fdfcff40ff1fc0f7f0fd0fff3f031000c030fc0cff000f1
noncomputable def c4244tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcfffe3c3fcf3ff3c0f8f0feffff403f203fc8f3fe
noncomputable def c4244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c4244tl c4244tr
noncomputable def c4244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c4244t⟩
theorem c4244tl_closed : every (GhostNGram.checkLocal c4244M c4244S 2) c4244tl.values = true := by
  decide +kernel
theorem c4244tr_closed : every (GhostNGram.checkLocal c4244M c4244S 2) c4244tr.values = true := by
  decide +kernel
theorem c4244t_closed : every (GhostNGram.checkLocal c4244M c4244S 2) c4244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c4244tl c4244tr (by decide +kernel) c4244tl_closed c4244tr_closed
noncomputable def c4244 : VerifiedNonhalting4 := ⟨c4244M,
  GhostNGram.check_neverHalts c4244M c4244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4244t_closed)⟩
noncomputable def c4245M : Machine 4 := unpackMachine4 23080319477
noncomputable def c4245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd0fc8cfdf3f4ffdf0c40f100c0cfc3ff3c3d
noncomputable def c4245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffe33fbcfe0ff8cff
noncomputable def c4245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4245tl c4245tr
noncomputable def c4245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4245t⟩
theorem c4245tl_closed : every (GhostNGram.checkLocal c4245M c4245S 1) c4245tl.values = true := by
  decide +kernel
theorem c4245tr_closed : every (GhostNGram.checkLocal c4245M c4245S 1) c4245tr.values = true := by
  decide +kernel
theorem c4245t_closed : every (GhostNGram.checkLocal c4245M c4245S 1) c4245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4245tl c4245tr (by decide +kernel) c4245tl_closed c4245tr_closed
noncomputable def c4245 : VerifiedNonhalting4 := ⟨c4245M,
  GhostNGram.check_neverHalts c4245M c4245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4245t_closed)⟩
noncomputable def c4246M : Machine 4 := unpackMachine4 2603399477
noncomputable def c4246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c40f1c3c4cfc00c3c3030f3cfc
noncomputable def c4246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f3fcbff2f0f83f2f0c80f2c3cb3f2
noncomputable def c4246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4246tl c4246tr
noncomputable def c4246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4246t⟩
theorem c4246tl_closed : every (GhostNGram.checkLocal c4246M c4246S 1) c4246tl.values = true := by
  decide +kernel
theorem c4246tr_closed : every (GhostNGram.checkLocal c4246M c4246S 1) c4246tr.values = true := by
  decide +kernel
theorem c4246t_closed : every (GhostNGram.checkLocal c4246M c4246S 1) c4246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4246tl c4246tr (by decide +kernel) c4246tl_closed c4246tr_closed
noncomputable def c4246 : VerifiedNonhalting4 := ⟨c4246M,
  GhostNGram.check_neverHalts c4246M c4246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4246t_closed)⟩
noncomputable def c4247M : Machine 4 := unpackMachine4 15403399477
noncomputable def c4247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13337cfc00c3c3033f0c31
noncomputable def c4247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff0f80fec3fbff20fcb3f23fc8c3e
noncomputable def c4247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4247tl c4247tr
noncomputable def c4247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4247t⟩
theorem c4247tl_closed : every (GhostNGram.checkLocal c4247M c4247S 1) c4247tl.values = true := by
  decide +kernel
theorem c4247tr_closed : every (GhostNGram.checkLocal c4247M c4247S 1) c4247tr.values = true := by
  decide +kernel
theorem c4247t_closed : every (GhostNGram.checkLocal c4247M c4247S 1) c4247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4247tl c4247tr (by decide +kernel) c4247tl_closed c4247tr_closed
noncomputable def c4247 : VerifiedNonhalting4 := ⟨c4247M,
  GhostNGram.check_neverHalts c4247M c4247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4247t_closed)⟩
noncomputable def c4248M : Machine 4 := unpackMachine4 1323439477
noncomputable def c4248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff13ff00f10fc43f0cfc00f000c3c30c3c0cfc
noncomputable def c4248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f3ffbffe0c3ccfef3f83f2f337c32f0f83fe
noncomputable def c4248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4248tl c4248tr
noncomputable def c4248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4248t⟩
theorem c4248tl_closed : every (GhostNGram.checkLocal c4248M c4248S 1) c4248tl.values = true := by
  decide +kernel
theorem c4248tr_closed : every (GhostNGram.checkLocal c4248M c4248S 1) c4248tr.values = true := by
  decide +kernel
theorem c4248t_closed : every (GhostNGram.checkLocal c4248M c4248S 1) c4248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4248tl c4248tr (by decide +kernel) c4248tl_closed c4248tr_closed
noncomputable def c4248 : VerifiedNonhalting4 := ⟨c4248M,
  GhostNGram.check_neverHalts c4248M c4248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4248t_closed)⟩
noncomputable def c4249M : Machine 4 := unpackMachine4 2603439477
noncomputable def c4249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3fff20fc8ff2f0fbccdc3c4ccdf3f0030f0c0cfc03c7c32
noncomputable def c4249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4249t⟩
theorem c4249t_closed : every (GhostNGram.checkLocal c4249M c4249S 1) c4249t.values = true := by
  decide +kernel
noncomputable def c4249 : VerifiedNonhalting4 := ⟨c4249M,
  GhostNGram.check_neverHalts c4249M c4249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4249t_closed)⟩
noncomputable def c4250M : Machine 4 := unpackMachine4 3883439477
noncomputable def c4250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0f13337ccd33f3cfc00c3c3030f00f1
noncomputable def c4250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f3fcbff2c3c83f2cfcbc3e
noncomputable def c4250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4250tl c4250tr
noncomputable def c4250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4250t⟩
theorem c4250tl_closed : every (GhostNGram.checkLocal c4250M c4250S 1) c4250tl.values = true := by
  decide +kernel
theorem c4250tr_closed : every (GhostNGram.checkLocal c4250M c4250S 1) c4250tr.values = true := by
  decide +kernel
theorem c4250t_closed : every (GhostNGram.checkLocal c4250M c4250S 1) c4250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4250tl c4250tr (by decide +kernel) c4250tl_closed c4250tr_closed
noncomputable def c4250 : VerifiedNonhalting4 := ⟨c4250M,
  GhostNGram.check_neverHalts c4250M c4250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4250t_closed)⟩
noncomputable def c4251M : Machine 4 := unpackMachine4 7723439477
noncomputable def c4251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3340f13334ffc33f3cfcfff3c3c00f0c3cf3c0030f0c3f30ffc3f3c
noncomputable def c4251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ff3fbc3efcfbffe0fcbf32f3cbc32ff34c323ccbff2
noncomputable def c4251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c4251tl c4251tr
noncomputable def c4251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4251t⟩
theorem c4251tl_closed : every (GhostNGram.checkLocal c4251M c4251S 1) c4251tl.values = true := by
  decide +kernel
theorem c4251tr_closed : every (GhostNGram.checkLocal c4251M c4251S 1) c4251tr.values = true := by
  decide +kernel
theorem c4251t_closed : every (GhostNGram.checkLocal c4251M c4251S 1) c4251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c4251tl c4251tr (by decide +kernel) c4251tl_closed c4251tr_closed
noncomputable def c4251 : VerifiedNonhalting4 := ⟨c4251M,
  GhostNGram.check_neverHalts c4251M c4251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4251t_closed)⟩
noncomputable def c4252M : Machine 4 := unpackMachine4 15403439477
noncomputable def c4252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3c4ccdf3340f100c3c3033f0cf1
noncomputable def c4252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cfc3fef0f8cfef3f8ffe
noncomputable def c4252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4252tl c4252tr
noncomputable def c4252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4252t⟩
theorem c4252tl_closed : every (GhostNGram.checkLocal c4252M c4252S 1) c4252tl.values = true := by
  decide +kernel
theorem c4252tr_closed : every (GhostNGram.checkLocal c4252M c4252S 1) c4252tr.values = true := by
  decide +kernel
theorem c4252t_closed : every (GhostNGram.checkLocal c4252M c4252S 1) c4252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4252tl c4252tr (by decide +kernel) c4252tl_closed c4252tr_closed
noncomputable def c4252 : VerifiedNonhalting4 := ⟨c4252M,
  GhostNGram.check_neverHalts c4252M c4252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4252t_closed)⟩
noncomputable def c4253M : Machine 4 := unpackMachine4 16683439477
noncomputable def c4253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f0fc8cf2f3cbc3ef3340f13337c3c00c3c3033f3c32
noncomputable def c4253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4253t⟩
theorem c4253t_closed : every (GhostNGram.checkLocal c4253M c4253S 1) c4253t.values = true := by
  decide +kernel
noncomputable def c4253 : VerifiedNonhalting4 := ⟨c4253M,
  GhostNGram.check_neverHalts c4253M c4253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4253t_closed)⟩
noncomputable def c4254M : Machine 4 := unpackMachine4 20523439477
noncomputable def c4254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33340f10fc4ffc33f3cfcfff3f3cffc3c3c03c0030f0c3f30f3c00fc
noncomputable def c4254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffcfe3cfbf3efff8c3e0fcbff2fcc8fcdff37c32f3cbc3e
noncomputable def c4254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4254tl c4254tr
noncomputable def c4254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4254t⟩
theorem c4254tl_closed : every (GhostNGram.checkLocal c4254M c4254S 1) c4254tl.values = true := by
  decide +kernel
theorem c4254tr_closed : every (GhostNGram.checkLocal c4254M c4254S 1) c4254tr.values = true := by
  decide +kernel
theorem c4254t_closed : every (GhostNGram.checkLocal c4254M c4254S 1) c4254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4254tl c4254tr (by decide +kernel) c4254tl_closed c4254tr_closed
noncomputable def c4254 : VerifiedNonhalting4 := ⟨c4254M,
  GhostNGram.check_neverHalts c4254M c4254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4254t_closed)⟩
noncomputable def c4255M : Machine 4 := unpackMachine4 21803439477
noncomputable def c4255tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8f6747d37927b98074dbc9ee747d36f23d98074de49ee6000123000380038940000000060269380001808ace0000600003e597894
noncomputable def c4255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b3dbe8fa4ddcf63a3e937b3d8e8fa4ddcf6fa3e9340038e996450001965ca077348003a1d3c56000e874003be99645
noncomputable def c4255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4255tll c4255tlr
noncomputable def c4255trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdcf63a3e748f1ebe999b2dcf6000e74bb3d80039d20000cb94e08078800058edcd20000e08f15800038200000194e08f1e8e999b2
noncomputable def c4255trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78d1f4cf701e201d32be7b9d1f47ef8f6747d1fbc000532cb9fdcf6fa3e74bb3dbe8f9d201e34cb3b7a7b980747a7
noncomputable def c4255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4070973176274) c4255trl c4255trr
noncomputable def c4255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1039045032525) c4255tl c4255tr
noncomputable def c4255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f4c8e99cb2f47d003a3e8f1d1f4cb00018000), (unpackWindows 10 3 5 0xf1ef67bdcf71ece7b980f13c57b9a40038000), c4255t⟩
theorem c4255tll_closed : every (GhostNGram.checkLocal c4255M c4255S 2) c4255tll.values = true := by
  decide +kernel
theorem c4255tlr_closed : every (GhostNGram.checkLocal c4255M c4255S 2) c4255tlr.values = true := by
  decide +kernel
theorem c4255tl_closed : every (GhostNGram.checkLocal c4255M c4255S 2) c4255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4255tll c4255tlr (by decide +kernel) c4255tll_closed c4255tlr_closed
theorem c4255trl_closed : every (GhostNGram.checkLocal c4255M c4255S 2) c4255trl.values = true := by
  decide +kernel
theorem c4255trr_closed : every (GhostNGram.checkLocal c4255M c4255S 2) c4255trr.values = true := by
  decide +kernel
theorem c4255tr_closed : every (GhostNGram.checkLocal c4255M c4255S 2) c4255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4070973176274) c4255trl c4255trr (by decide +kernel) c4255trl_closed c4255trr_closed
theorem c4255t_closed : every (GhostNGram.checkLocal c4255M c4255S 2) c4255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1039045032525) c4255tl c4255tr (by decide +kernel) c4255tl_closed c4255tr_closed
noncomputable def c4255 : VerifiedNonhalting4 := ⟨c4255M,
  GhostNGram.check_neverHalts c4255M c4255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4255t_closed)⟩
noncomputable def c4256M : Machine 4 := unpackMachine4 23083439477
noncomputable def c4256tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c4256tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337ffc33f3cfc3ff00f1
noncomputable def c4256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c4256tll c4256tlr
noncomputable def c4256trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbcf2f0cbf3203c83f2
noncomputable def c4256trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffcfefcf80fe33fbffe
noncomputable def c4256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4256trl c4256trr
noncomputable def c4256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c4256tl c4256tr
noncomputable def c4256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4256t⟩
theorem c4256tll_closed : every (GhostNGram.checkLocal c4256M c4256S 1) c4256tll.values = true := by
  decide +kernel
theorem c4256tlr_closed : every (GhostNGram.checkLocal c4256M c4256S 1) c4256tlr.values = true := by
  decide +kernel
theorem c4256tl_closed : every (GhostNGram.checkLocal c4256M c4256S 1) c4256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c4256tll c4256tlr (by decide +kernel) c4256tll_closed c4256tlr_closed
theorem c4256trl_closed : every (GhostNGram.checkLocal c4256M c4256S 1) c4256trl.values = true := by
  decide +kernel
theorem c4256trr_closed : every (GhostNGram.checkLocal c4256M c4256S 1) c4256trr.values = true := by
  decide +kernel
theorem c4256tr_closed : every (GhostNGram.checkLocal c4256M c4256S 1) c4256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4256trl c4256trr (by decide +kernel) c4256trl_closed c4256trr_closed
theorem c4256t_closed : every (GhostNGram.checkLocal c4256M c4256S 1) c4256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c4256tl c4256tr (by decide +kernel) c4256tl_closed c4256tr_closed
noncomputable def c4256 : VerifiedNonhalting4 := ⟨c4256M,
  GhostNGram.check_neverHalts c4256M c4256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4256t_closed)⟩
noncomputable def c4257M : Machine 4 := unpackMachine4 2603479477
noncomputable def c4257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc0ff3cbc3233c83f233f703103c7c3c00c3c3033f3cfd
noncomputable def c4257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4257t⟩
theorem c4257t_closed : every (GhostNGram.checkLocal c4257M c4257S 1) c4257t.values = true := by
  decide +kernel
noncomputable def c4257 : VerifiedNonhalting4 := ⟨c4257M,
  GhostNGram.check_neverHalts c4257M c4257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4257t_closed)⟩
noncomputable def c4258M : Machine 4 := unpackMachine4 15403479477
noncomputable def c4258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0ffc3ef0c83f233f80f133f4cfc00c3c30f0c7cfd
noncomputable def c4258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4258t⟩
theorem c4258t_closed : every (GhostNGram.checkLocal c4258M c4258S 1) c4258t.values = true := by
  decide +kernel
noncomputable def c4258 : VerifiedNonhalting4 := ⟨c4258M,
  GhostNGram.check_neverHalts c4258M c4258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4258t_closed)⟩
noncomputable def c4259M : Machine 4 := unpackMachine4 1323519477
noncomputable def c4259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdc3f0cfc00c3c3003f3cfc
noncomputable def c4259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfffc8c3e0fcb3f23fcbc3e
noncomputable def c4259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4259tl c4259tr
noncomputable def c4259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4259t⟩
theorem c4259tl_closed : every (GhostNGram.checkLocal c4259M c4259S 1) c4259tl.values = true := by
  decide +kernel
theorem c4259tr_closed : every (GhostNGram.checkLocal c4259M c4259S 1) c4259tr.values = true := by
  decide +kernel
theorem c4259t_closed : every (GhostNGram.checkLocal c4259M c4259S 1) c4259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4259tl c4259tr (by decide +kernel) c4259tl_closed c4259tr_closed
noncomputable def c4259 : VerifiedNonhalting4 := ⟨c4259M,
  GhostNGram.check_neverHalts c4259M c4259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4259t_closed)⟩
noncomputable def c4260M : Machine 4 := unpackMachine4 3883519477
noncomputable def c4260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f7c32f3f00f100c3c3033f30f1
noncomputable def c4260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff0f80fe3fcbff230fb0fe
noncomputable def c4260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4260tl c4260tr
noncomputable def c4260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4260t⟩
theorem c4260tl_closed : every (GhostNGram.checkLocal c4260M c4260S 1) c4260tl.values = true := by
  decide +kernel
theorem c4260tr_closed : every (GhostNGram.checkLocal c4260M c4260S 1) c4260tr.values = true := by
  decide +kernel
theorem c4260t_closed : every (GhostNGram.checkLocal c4260M c4260S 1) c4260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4260tl c4260tr (by decide +kernel) c4260tl_closed c4260tr_closed
noncomputable def c4260 : VerifiedNonhalting4 := ⟨c4260M,
  GhostNGram.check_neverHalts c4260M c4260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4260t_closed)⟩
noncomputable def c4261M : Machine 4 := unpackMachine4 7723519477
noncomputable def c4261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7ffc03c7cfcfcf0cfc3ff033cffc3c3cfcc0030f0c0330f3c0f3c
noncomputable def c4261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3fcfef0fbf3efff8ff2f3c83f2fcc8ffdfff7c3233cbff2
noncomputable def c4261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4261tl c4261tr
noncomputable def c4261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4261t⟩
theorem c4261tl_closed : every (GhostNGram.checkLocal c4261M c4261S 1) c4261tl.values = true := by
  decide +kernel
theorem c4261tr_closed : every (GhostNGram.checkLocal c4261M c4261S 1) c4261tr.values = true := by
  decide +kernel
theorem c4261t_closed : every (GhostNGram.checkLocal c4261M c4261S 1) c4261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4261tl c4261tr (by decide +kernel) c4261tl_closed c4261tr_closed
noncomputable def c4261 : VerifiedNonhalting4 := ⟨c4261M,
  GhostNGram.check_neverHalts c4261M c4261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4261t_closed)⟩
noncomputable def c4262M : Machine 4 := unpackMachine4 9003519477
noncomputable def c4262tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2efb8e347acbbee000df12efbd1727acbbef25c9eb0edbd1727ac3b6e38d1eb0003c972694000f45c9a51e93800018000000000601a938000180000e000da50edbc9727ac
noncomputable def c4262tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbbef45c96f4edb8e345bd3b6f25c96f6efbc9725bd3b6f45c96f4003c9725b5000f45c96d4ed4800389d000125c8a040005172281bbd2000e2740038e345b5
noncomputable def c4262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4262tll c4262tlr
noncomputable def c4262trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6ddf1a2ef29f77c68bbca6ddeb92ef29f77ae4bbca01db1a2ef28076800048e7dde000123800000653823b520000e0aef480003820000b914e08076ae4bbca
noncomputable def c4262trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6ddf1a2e57df77c68b95f6ddeb92e57df77ae4b95f01db1a2e57db778071a277dde01c689c000468b91f7dde01c6f480002e4b91f01da01c689c076ae4b95f
noncomputable def c4262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887504374738) c4262trl c4262trr
noncomputable def c4262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3228622341565) c4262tl c4262tr
noncomputable def c4262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1c6945ca4b900718d16b92c0018000), (unpackWindows 9 3 5 0x5df73b6efbbdb7780edbbd276a40038000), c4262t⟩
theorem c4262tll_closed : every (GhostNGram.checkLocal c4262M c4262S 2) c4262tll.values = true := by
  decide +kernel
theorem c4262tlr_closed : every (GhostNGram.checkLocal c4262M c4262S 2) c4262tlr.values = true := by
  decide +kernel
theorem c4262tl_closed : every (GhostNGram.checkLocal c4262M c4262S 2) c4262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4262tll c4262tlr (by decide +kernel) c4262tll_closed c4262tlr_closed
theorem c4262trl_closed : every (GhostNGram.checkLocal c4262M c4262S 2) c4262trl.values = true := by
  decide +kernel
theorem c4262trr_closed : every (GhostNGram.checkLocal c4262M c4262S 2) c4262trr.values = true := by
  decide +kernel
theorem c4262tr_closed : every (GhostNGram.checkLocal c4262M c4262S 2) c4262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887504374738) c4262trl c4262trr (by decide +kernel) c4262trl_closed c4262trr_closed
theorem c4262t_closed : every (GhostNGram.checkLocal c4262M c4262S 2) c4262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3228622341565) c4262tl c4262tr (by decide +kernel) c4262tl_closed c4262tr_closed
noncomputable def c4262 : VerifiedNonhalting4 := ⟨c4262M,
  GhostNGram.check_neverHalts c4262M c4262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4262t_closed)⟩
noncomputable def c4263M : Machine 4 := unpackMachine4 10283519477
noncomputable def c4263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20cfc8f0fdfc3f7f0323c3f3f0fc000c3f0300c3f000f1
noncomputable def c4263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3fff3e0cf3cf3cf03cf83f3efcfc8f03efc0f8ff3e
noncomputable def c4263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c4263tl c4263tr
noncomputable def c4263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4263t⟩
theorem c4263tl_closed : every (GhostNGram.checkLocal c4263M c4263S 2) c4263tl.values = true := by
  decide +kernel
theorem c4263tr_closed : every (GhostNGram.checkLocal c4263M c4263S 2) c4263tr.values = true := by
  decide +kernel
theorem c4263t_closed : every (GhostNGram.checkLocal c4263M c4263S 2) c4263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c4263tl c4263tr (by decide +kernel) c4263tl_closed c4263tr_closed
noncomputable def c4263 : VerifiedNonhalting4 := ⟨c4263M,
  GhostNGram.check_neverHalts c4263M c4263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4263t_closed)⟩
noncomputable def c4264M : Machine 4 := unpackMachine4 14123519477
noncomputable def c4264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc3ef0c83f20ffc0f133f4cfc00c3c30f3f3cfd
noncomputable def c4264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4264t⟩
theorem c4264t_closed : every (GhostNGram.checkLocal c4264M c4264S 1) c4264t.values = true := by
  decide +kernel
noncomputable def c4264 : VerifiedNonhalting4 := ⟨c4264M,
  GhostNGram.check_neverHalts c4264M c4264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4264t_closed)⟩
noncomputable def c4265M : Machine 4 := unpackMachine4 15403519477
noncomputable def c4265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff0fcbc3e0ffccfdf3f4cfc00c3c3003c7c32
noncomputable def c4265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4265t⟩
theorem c4265t_closed : every (GhostNGram.checkLocal c4265M c4265S 1) c4265t.values = true := by
  decide +kernel
noncomputable def c4265 : VerifiedNonhalting4 := ⟨c4265M,
  GhostNGram.check_neverHalts c4265M c4265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4265t_closed)⟩
noncomputable def c4266M : Machine 4 := unpackMachine4 16683519477
noncomputable def c4266t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fbc3e33f83fff0c8cfdf3f4cfc00c3c3003c43f2
noncomputable def c4266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4266t⟩
theorem c4266t_closed : every (GhostNGram.checkLocal c4266M c4266S 1) c4266t.values = true := by
  decide +kernel
noncomputable def c4266 : VerifiedNonhalting4 := ⟨c4266M,
  GhostNGram.check_neverHalts c4266M c4266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4266t_closed)⟩
noncomputable def c4267M : Machine 4 := unpackMachine4 20523519477
noncomputable def c4267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7ffc03c43f133f03fc00c3c300fc0ffc
noncomputable def c4267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffe0ffcfff33fbcfef0c83f2f0f8ffe
noncomputable def c4267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4267tl c4267tr
noncomputable def c4267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4267t⟩
theorem c4267tl_closed : every (GhostNGram.checkLocal c4267M c4267S 1) c4267tl.values = true := by
  decide +kernel
theorem c4267tr_closed : every (GhostNGram.checkLocal c4267M c4267S 1) c4267tr.values = true := by
  decide +kernel
theorem c4267t_closed : every (GhostNGram.checkLocal c4267M c4267S 1) c4267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4267tl c4267tr (by decide +kernel) c4267tl_closed c4267tr_closed
noncomputable def c4267 : VerifiedNonhalting4 := ⟨c4267M,
  GhostNGram.check_neverHalts c4267M c4267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4267t_closed)⟩
noncomputable def c4268M : Machine 4 := unpackMachine4 21803519477
noncomputable def c4268tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38e375b5000f7add6d40005d732813b52000e2772f4800389d000e000da50003dd7369400000000601a9380001807a4e00006000000003281
noncomputable def c4268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b7238ddeb80002e6538201da0001239f97800048e3b520000e0b2f48000382cbf238deaf4edcdeb7abdcbf37adeaf40000065382
noncomputable def c4268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021277600445) c4268tll c4268tlr
noncomputable def c4268trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b97d6f5cde7e5f5bd7379f978071cde6e5f1bd7379f97c6f5cdecbf238ddf5b2fcdeb77d6cbf2000df18076c6ebcce01db5baf339b978071cde
noncomputable def c4268trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7e5f5bd6f9df97c6f5be701db5bd6f9db97d6f5be77e5e01c6e9c076c6f5be700015bae67c0768071ba76e5e01c6e9db97c6f5be7
noncomputable def c4268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74365343) c4268trl c4268trr
noncomputable def c4268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021362010030) c4268tl c4268tr
noncomputable def c4268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f5b8e37adeb1bd6eb98071add71bac0018000), (unpackWindows 9 3 5 0x65f93b72fcbdb9780edcbd276a40038000), c4268t⟩
theorem c4268tll_closed : every (GhostNGram.checkLocal c4268M c4268S 2) c4268tll.values = true := by
  decide +kernel
theorem c4268tlr_closed : every (GhostNGram.checkLocal c4268M c4268S 2) c4268tlr.values = true := by
  decide +kernel
theorem c4268tl_closed : every (GhostNGram.checkLocal c4268M c4268S 2) c4268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021277600445) c4268tll c4268tlr (by decide +kernel) c4268tll_closed c4268tlr_closed
theorem c4268trl_closed : every (GhostNGram.checkLocal c4268M c4268S 2) c4268trl.values = true := by
  decide +kernel
theorem c4268trr_closed : every (GhostNGram.checkLocal c4268M c4268S 2) c4268trr.values = true := by
  decide +kernel
theorem c4268tr_closed : every (GhostNGram.checkLocal c4268M c4268S 2) c4268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74365343) c4268trl c4268trr (by decide +kernel) c4268trl_closed c4268trr_closed
theorem c4268t_closed : every (GhostNGram.checkLocal c4268M c4268S 2) c4268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021362010030) c4268tl c4268tr (by decide +kernel) c4268tl_closed c4268tr_closed
noncomputable def c4268 : VerifiedNonhalting4 := ⟨c4268M,
  GhostNGram.check_neverHalts c4268M c4268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4268t_closed)⟩
noncomputable def c4269M : Machine 4 := unpackMachine4 23083519477
noncomputable def c4269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233f7cfdf0c8ffc00c3c3033f00f1
noncomputable def c4269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcffe33fbcfe0ffbffe
noncomputable def c4269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c4269tl c4269tr
noncomputable def c4269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4269t⟩
theorem c4269tl_closed : every (GhostNGram.checkLocal c4269M c4269S 1) c4269tl.values = true := by
  decide +kernel
theorem c4269tr_closed : every (GhostNGram.checkLocal c4269M c4269S 1) c4269tr.values = true := by
  decide +kernel
theorem c4269t_closed : every (GhostNGram.checkLocal c4269M c4269S 1) c4269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c4269tl c4269tr (by decide +kernel) c4269tl_closed c4269tr_closed
noncomputable def c4269 : VerifiedNonhalting4 := ⟨c4269M,
  GhostNGram.check_neverHalts c4269M c4269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4269t_closed)⟩
noncomputable def c4270M : Machine 4 := unpackMachine4 3950567477
noncomputable def c4270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8cf1f3c43f2f3f00f100c303033f30f1
noncomputable def c4270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc03f00cccfcff8ffec0fbc3e0ffbffe
noncomputable def c4270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4270tl c4270tr
noncomputable def c4270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4270t⟩
theorem c4270tl_closed : every (GhostNGram.checkLocal c4270M c4270S 1) c4270tl.values = true := by
  decide +kernel
theorem c4270tr_closed : every (GhostNGram.checkLocal c4270M c4270S 1) c4270tr.values = true := by
  decide +kernel
theorem c4270t_closed : every (GhostNGram.checkLocal c4270M c4270S 1) c4270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4270tl c4270tr (by decide +kernel) c4270tl_closed c4270tr_closed
noncomputable def c4270 : VerifiedNonhalting4 := ⟨c4270M,
  GhostNGram.check_neverHalts c4270M c4270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4270t_closed)⟩
noncomputable def c4271M : Machine 4 := unpackMachine4 5230567477
noncomputable def c4271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8cf1f3c43f2f3f00f100c303033f30f1
noncomputable def c4271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc03c03cccf3ffbffef0f83fecff8003
noncomputable def c4271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4271tl c4271tr
noncomputable def c4271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4271t⟩
theorem c4271tl_closed : every (GhostNGram.checkLocal c4271M c4271S 1) c4271tl.values = true := by
  decide +kernel
theorem c4271tr_closed : every (GhostNGram.checkLocal c4271M c4271S 1) c4271tr.values = true := by
  decide +kernel
theorem c4271t_closed : every (GhostNGram.checkLocal c4271M c4271S 1) c4271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4271tl c4271tr (by decide +kernel) c4271tl_closed c4271tr_closed
noncomputable def c4271 : VerifiedNonhalting4 := ⟨c4271M,
  GhostNGram.check_neverHalts c4271M c4271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4271t_closed)⟩
noncomputable def c4272M : Machine 4 := unpackMachine4 11630567477
noncomputable def c4272tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x77800058e00000194e0800033793823bd6386f3c4ef58003ca10001666f284ef5ee1bcf1000f666df91ebe0070dd87af90dc3760003800379400000000601eb4000018000110b337200000003281
noncomputable def c4272tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3bea386e19cefaee1b86701df0dc2d5c003ee1663f01de01c2d5cefa80038673bd7b85b8cc00042cc91f3bd6385b8ccef5800040301df0de6ab8077c2cc5ee0001664900c0038e1663f
noncomputable def c4272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078535342) c4272tl c4272tr
noncomputable def c4272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x370d8e1bb337b85870b437000e10b300018000), (unpackWindows 4 3 5 0x1de77ac0038000), c4272t⟩
theorem c4272tl_closed : every (GhostNGram.checkLocal c4272M c4272S 2) c4272tl.values = true := by
  decide +kernel
theorem c4272tr_closed : every (GhostNGram.checkLocal c4272M c4272S 2) c4272tr.values = true := by
  decide +kernel
theorem c4272t_closed : every (GhostNGram.checkLocal c4272M c4272S 2) c4272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078535342) c4272tl c4272tr (by decide +kernel) c4272tl_closed c4272tr_closed
noncomputable def c4272 : VerifiedNonhalting4 := ⟨c4272M,
  GhostNGram.check_neverHalts c4272M c4272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4272t_closed)⟩
noncomputable def c4273M : Machine 4 := unpackMachine4 16750567477
noncomputable def c4273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc030fc8cf1f3c4cfc00c303003c7c3e
noncomputable def c4273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4273t⟩
theorem c4273t_closed : every (GhostNGram.checkLocal c4273M c4273S 1) c4273t.values = true := by
  decide +kernel
noncomputable def c4273 : VerifiedNonhalting4 := ⟨c4273M,
  GhostNGram.check_neverHalts c4273M c4273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4273t_closed)⟩
noncomputable def c4274M : Machine 4 := unpackMachine4 18030567477
noncomputable def c4274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfffff83fe3ffbc030fc8cf1f3c4cfc00c303003c7c3e
noncomputable def c4274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4274t⟩
theorem c4274t_closed : every (GhostNGram.checkLocal c4274M c4274S 1) c4274t.values = true := by
  decide +kernel
noncomputable def c4274 : VerifiedNonhalting4 := ⟨c4274M,
  GhostNGram.check_neverHalts c4274M c4274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4274t_closed)⟩
noncomputable def c4275M : Machine 4 := unpackMachine4 20590567477
noncomputable def c4275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7ffc03c4cf1f3f03fc00c303033f0ffc
noncomputable def c4275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc03f0fccff0ff8ffef0f8cfef3fbffe
noncomputable def c4275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4275tl c4275tr
noncomputable def c4275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4275t⟩
theorem c4275tl_closed : every (GhostNGram.checkLocal c4275M c4275S 1) c4275tl.values = true := by
  decide +kernel
theorem c4275tr_closed : every (GhostNGram.checkLocal c4275M c4275S 1) c4275tr.values = true := by
  decide +kernel
theorem c4275t_closed : every (GhostNGram.checkLocal c4275M c4275S 1) c4275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4275tl c4275tr (by decide +kernel) c4275tl_closed c4275tr_closed
noncomputable def c4275 : VerifiedNonhalting4 := ⟨c4275M,
  GhostNGram.check_neverHalts c4275M c4275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4275t_closed)⟩
noncomputable def c4276M : Machine 4 := unpackMachine4 23150567477
noncomputable def c4276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc030fc8cf1f3c4cfc00c303003c7c3e
noncomputable def c4276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4276t⟩
theorem c4276t_closed : every (GhostNGram.checkLocal c4276M c4276S 1) c4276t.values = true := by
  decide +kernel
noncomputable def c4276 : VerifiedNonhalting4 := ⟨c4276M,
  GhostNGram.check_neverHalts c4276M c4276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4276t_closed)⟩
noncomputable def c4277M : Machine 4 := unpackMachine4 24430567477
noncomputable def c4277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e33c7cf10fc83fc3ff00fc00c303033f00f1
noncomputable def c4277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc030f0cffef3f83fefffbc3f
noncomputable def c4277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c4277tl c4277tr
noncomputable def c4277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4277t⟩
theorem c4277tl_closed : every (GhostNGram.checkLocal c4277M c4277S 1) c4277tl.values = true := by
  decide +kernel
theorem c4277tr_closed : every (GhostNGram.checkLocal c4277M c4277S 1) c4277tr.values = true := by
  decide +kernel
theorem c4277t_closed : every (GhostNGram.checkLocal c4277M c4277S 1) c4277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c4277tl c4277tr (by decide +kernel) c4277tl_closed c4277tr_closed
noncomputable def c4277 : VerifiedNonhalting4 := ⟨c4277M,
  GhostNGram.check_neverHalts c4277M c4277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4277t_closed)⟩
noncomputable def c4278M : Machine 4 := unpackMachine4 174575477
noncomputable def c4278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333703103c70f1f0f0cfc00c3c30c0f3cfc
noncomputable def c4278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cff2ffcbc3ef3c83f230cbc3233cb3f2
noncomputable def c4278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4278tl c4278tr
noncomputable def c4278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4278t⟩
theorem c4278tl_closed : every (GhostNGram.checkLocal c4278M c4278S 1) c4278tl.values = true := by
  decide +kernel
theorem c4278tr_closed : every (GhostNGram.checkLocal c4278M c4278S 1) c4278tr.values = true := by
  decide +kernel
theorem c4278t_closed : every (GhostNGram.checkLocal c4278M c4278S 1) c4278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4278tl c4278tr (by decide +kernel) c4278tl_closed c4278tr_closed
noncomputable def c4278 : VerifiedNonhalting4 := ⟨c4278M,
  GhostNGram.check_neverHalts c4278M c4278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4278t_closed)⟩
noncomputable def c4279M : Machine 4 := unpackMachine4 174583477
noncomputable def c4279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc034ccdc0c40f1c3c4cfcf3f0c3c00c3c30f0f0031
noncomputable def c4279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00f3f23fcbff233cbcf2f0c80f2c3c83f2
noncomputable def c4279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4279tl c4279tr
noncomputable def c4279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4279t⟩
theorem c4279tl_closed : every (GhostNGram.checkLocal c4279M c4279S 1) c4279tl.values = true := by
  decide +kernel
theorem c4279tr_closed : every (GhostNGram.checkLocal c4279M c4279S 1) c4279tr.values = true := by
  decide +kernel
theorem c4279t_closed : every (GhostNGram.checkLocal c4279M c4279S 1) c4279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4279tl c4279tr (by decide +kernel) c4279tl_closed c4279tr_closed
noncomputable def c4279 : VerifiedNonhalting4 := ⟨c4279M,
  GhostNGram.check_neverHalts c4279M c4279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4279t_closed)⟩
noncomputable def c4280M : Machine 4 := unpackMachine4 174591477
noncomputable def c4280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1c3c4ccd33f3cfc00c3c30f0f3031
noncomputable def c4280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f03ef0f8c03cfc8ff233cbcf20fcbff2
noncomputable def c4280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4280tl c4280tr
noncomputable def c4280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4280t⟩
theorem c4280tl_closed : every (GhostNGram.checkLocal c4280M c4280S 1) c4280tl.values = true := by
  decide +kernel
theorem c4280tr_closed : every (GhostNGram.checkLocal c4280M c4280S 1) c4280tr.values = true := by
  decide +kernel
theorem c4280t_closed : every (GhostNGram.checkLocal c4280M c4280S 1) c4280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4280tl c4280tr (by decide +kernel) c4280tl_closed c4280tr_closed
noncomputable def c4280 : VerifiedNonhalting4 := ⟨c4280M,
  GhostNGram.check_neverHalts c4280M c4280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4280t_closed)⟩
noncomputable def c4281M : Machine 4 := unpackMachine4 174615477
noncomputable def c4281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7f3c33f033c00c3c30f0f0f3c
noncomputable def c4281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c3f2f0f8cf23337ccdf0cbcf2
noncomputable def c4281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c4281tl c4281tr
noncomputable def c4281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4281t⟩
theorem c4281tl_closed : every (GhostNGram.checkLocal c4281M c4281S 1) c4281tl.values = true := by
  decide +kernel
theorem c4281tr_closed : every (GhostNGram.checkLocal c4281M c4281S 1) c4281tr.values = true := by
  decide +kernel
theorem c4281t_closed : every (GhostNGram.checkLocal c4281M c4281S 1) c4281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c4281tl c4281tr (by decide +kernel) c4281tl_closed c4281tr_closed
noncomputable def c4281 : VerifiedNonhalting4 := ⟨c4281M,
  GhostNGram.check_neverHalts c4281M c4281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4281t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
