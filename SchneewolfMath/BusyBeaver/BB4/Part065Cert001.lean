import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def c141M : Machine 4 := unpackMachine4 10345445267
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03200cc830323c3c7f0f13c0c83031fc0c400cc00000030c000c430f1
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c00cf0330c03c30c33c333e3ccfbf03e000f8f03e00cfbf33e
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 10307053427
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c00c43c03f0003c3c000c00000c000c00cc0
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff2030c0cf0cc8f32003430d30c8cf2
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 10307077427
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330c00cf0000c303200cc800c300034033c000c430c0000003000000f0030d
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 10307093427
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf0cc830d30c8f3200c403c0cf0f000000c00330000d
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 10307101427
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf0cc830d30c8f3200c403c0cf0f000000c00330000d
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 10307109427
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cc80c330c830d00c833200c403c0cf0f000000c00330000d
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 10307117427
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c003030c3320c34c323cc803100f033c3c000003000300330000d
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 10307149427
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d00f033c00c4cc00000c003c00fc0
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033ccf230c83323cc8ff2
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 10307173427
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc403c0cf00310300cc00000c003c00fc0
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fc80c3033cf320cf4c320cc8cf2
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 10307197427
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf0cc833d30c8f3200c403c0cf0f000000c00330003d
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 10313445447
noncomputable def c151tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03c430f1c03c7c031003c4c0f1c00c7c33c000c7033c00000033c30cf0c031
noncomputable def c151tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3320cccb0332cc0c8033230cc83cf1cf3c4ccf1033c70cf1f33c43032
noncomputable def c151tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c151tll c151tlr
noncomputable def c151trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc330cccc33cc38330eccc380cc330c38030ec0c3b300e3ccc8300e3c03bc30e
noncomputable def c151trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccfcf33ccccf0333f0ccff333f00cf3033cfcc30f30f3cc30033fc0cf
noncomputable def c151tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249027) c151trl c151trr
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c151t⟩
theorem c151tll_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tll.values = true := by
  decide +kernel
theorem c151tlr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tlr.values = true := by
  decide +kernel
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c151tll c151tlr (by decide +kernel) c151tll_closed c151tlr_closed
theorem c151trl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trl.values = true := by
  decide +kernel
theorem c151trr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151trr.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249027) c151trl c151trr (by decide +kernel) c151trl_closed c151trr_closed
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 10319845447
noncomputable def c152tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00c7c33c000c70031c00f0033c000030000000f3033c
noncomputable def c152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc8f03200ccb0332cf3c430320c3c730f10f3c73032
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12337) c152tll c152tlr
noncomputable def c152trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c00c3c030fc0c3f0c38f30e3c038030ec0c3bc003
noncomputable def c152trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccf0c33f30cf0f33f00cff330cfcc30033fc0cf
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199875) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fcc00), c152t⟩
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tll.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlr.values = true := by
  decide +kernel
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12337) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trl.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trr.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199875) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 10326245447
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4f3cfcf3c3c000003c30f033c
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ff1ffc4cf1f0c4f31fcc7cf1
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bc0e0c3bcf20cc8f32fccbff2
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cff33bfce030cccf
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 10332645447
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf32f0c803230c833233c4c313cc433c000003c00c4ff1
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c0c3f33bfce033c30e3c38c0effc800ef03bf0e
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 10335845447
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf32f0c8ff130c83323cc403130c403c00003000cf0cf1
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3c3c0c3303c0cfff3bf0ef33bc0effc800e0c38003
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 10345445447
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0323c3c7f0f10c0cbf03100000033c000c430f1
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0330c00cf3c33cf33e3c0fbf03e0ccfbf33e
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 10348645447
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2fcc8cf20cc8c32f0c8f3233c4c313cc433c000003c00c4ff1
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cffffbf3ef3f833effcbc3e3cf80c3
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 10351845447
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf803323c0f8f0320c3c43032fc0c8f031000c73031f00f00000f0000c03c00cf3f031
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33f30cf3c33c00cffc30c0cc30c33f30c3fc00c30c33ccfbc33e0ccfb333efccf8f0c3
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 10367845447
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8f323fc4c32f0c8c313cc433c000003c00c4cf1
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3fffe030c0cf0cfbf3ef3cbff2f0fbcfe
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 10307045467
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c8ff2030cc320cc833c000003c00c4f32
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 10313445487
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c400f1c00c4c0310c0c7033c30cf0c03c00000c00000cf00031
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3320ccc8f03200ccb0332333c43032303c40cf1c33c73032
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c30330f330ecc00c30c3c0c38c30e0c03b300e00c38330e
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ccf3333c30cfcc33c0ccf0033f00cf3330c3cc3cf30cc0cf
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199875) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199875) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 10329445487
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c00f303c0cf30c00003000cc033c0
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320cc8c31cff0031c0c4f31
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c162tll c162tlr
noncomputable def c162trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf030c3b30e300c00efccbcf2ffcb00e
noncomputable def c162trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033f0cf333cc0fc30ccc33f0cf0f
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trl.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162trr.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 1) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 10345445487
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc8f032fc0cbf0f1cc3c4f0f10c0cbf0310c0c7303100cf0000030000c03c000c430f1
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cfcc33cf0cf0033c30c30330c30cffccfb333e3ccf8c33efc0f8033e0ccfb3003
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 10313445547
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8ccf10c0cb3032300c4c0f100000033c000c40cf1
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0033cc0cf0333f330eccccb300e0cc380cc3
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 10345445547
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032fc3c40cf10c0cbf03100000033c000c4f0f1
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33c00cf3c33ff33efc0f8333e3ccf80cc3
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 10371053207
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033ccf20cc8f323fc830d0cc400d0f000000c000c000c4c32
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 10406261207
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc34330d0c0340cf1333c7300d003c40031300c4f0c000000f0003f300c0f1
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033f333e0330cc0cfcc0fb33320c0f803320c0cb30320ccc8333e
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 10374269207
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30033c00f2000380cc300334303200000003100c340332
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 10406269207
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32003430d0334cc00000c003c00031
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0c30f0c03e0cc8f3203c833e
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 10371077207
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c00030030c0cc300c343032000000031000340332
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 10371117207
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf000ccf23fc80c30cc830d30c833100000310034f32
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 10371133207
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cf30c83323cc803100f4f000000c00330033d
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 10406341207
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d0ccf4f03d3c3c7f0f1fc0f40031fc0c4f0c000003f000fc30030f1
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33c0cc33ccfbf33e0033cf03efc0fbf032fccf4303200cc8333e
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 10371149207
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf33c8ff2030cc320cc803d00000310cf4f32
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 10371157207
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc83032cc0c80332300f4033d000000031300c4c33d
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c00cf3033c0ccf0330c3cc3cc00c30c3cc30f3cc3
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 10374381207
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3200f433d3cc4c310cc40f1cf030c00f0330000030000300031
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333c3cf030c30e3c380cfffcbcf23fcbf320cc8f3233c8c0e
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 10438245207
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033c00e33c8ff20c383320cc4c320f000000c000c000c4f32
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 10441445207
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3320ccc8ccf10c0cb3032003c4c0f1000000031300c40cf1
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c00cf3033c0ccf0cc3b330e0c03b300e00c380cc3
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 10470253207
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33100343c03f000313c000c00000c000c00cc0
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c33e030c0cf33c8ff230c83323cc803e
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 10470261207
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc37300d00c34ccf1303c40cf10c034c0313f30000313c30000003c00030c00f30000f1
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccf0330c333ecccf800cfcc0fb33320c0f803320c0cb30320ccc8033e
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 10470277207
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0030c0cc300cf80332000f80003000c8000d00c3430c0000003000000c43032
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 10470293207
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf00f83323cc833e0c340310034f000000c003300c32
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 10470301207
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf00f83323cc833e0c340310034f000000c003300c32
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 10470309207
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0cf80c33cc8c320cc803e0c340310034f000000c003300032
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 10470317207
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c003030c03e0cc8f320cf8032003430d33000003000f0000c4c32
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 10470333207
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf00f83323cc833e0cf403100f4f000000c003300c32
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 10470341207
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4333d3c0f4f0f1fc3c7f03dfc0c7f0c0000c430c000003f0003c30030f1
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cf0330cf33efccf800cf00cf8f03efc0fbf032fccf4303200cc8333e
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 10470349207
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200c403d0cf4cc00000c003c00fc0
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033c03e3cc8cf23fc833e
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 10470357207
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f30c30330f3003300f8033e0c30c303200cf4c032000c40000cc00030c0300f40332
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 10470373207
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf40310cc403d0300cc00000c003c00fc0
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0cf80c3033cff20cc8f3233c803e
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 10470397207
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf00f83323cc833e0cf403100f4f000000c003300c32
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 10473445207
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332fc3c43032fc0c830f1000000031fc0c4f0f1
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0330c00cf3c33cf33efc0f8033e0ccfbf33e
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 10959845227
noncomputable def c193tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c0f000c0c3003000003000cc033c0
noncomputable def c193tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f31f0c703130c43313f303cccf330ccfc300cc3330031
noncomputable def c193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c193tll c193tlr
noncomputable def c193trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3bf0e0c38ff2ffcb30e33c8f32fcc833230cbc32cccbcf2
noncomputable def c193trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f3f3033fcf3c3cccf30fcf0cf
noncomputable def c193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c193trl c193trr
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c193t⟩
theorem c193tll_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tll.values = true := by
  decide +kernel
theorem c193tlr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tlr.values = true := by
  decide +kernel
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c193tll c193tlr (by decide +kernel) c193tll_closed c193tlr_closed
theorem c193trl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193trl.values = true := by
  decide +kernel
theorem c193trr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193trr.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c193trl c193trr (by decide +kernel) c193trl_closed c193trr_closed
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 10966245227
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3130c8f0c00c4c31c3033c00003000cc00c0c
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3033cccff3cbff20cc8f32fcc830e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 10969445227
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3130c8f0c00c4c31c3033c00003000cc00c0c
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c0f3033cccff3cbff20cc8f32fcc830e
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 10991845227
noncomputable def c196tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c0f000c0c3003000003000cc033c0
noncomputable def c196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f31f0c703130c4331ff303cccf330ccfc300ccf330031
noncomputable def c196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c196tll c196tlr
noncomputable def c196trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3e0cf8ff2ffcb33e33c8f32fcc833230cbc32cccbcf2
noncomputable def c196trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3fff3033fcf3c3cccf33fcf0cf
noncomputable def c196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c196trl c196trr
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196tll_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tll.values = true := by
  decide +kernel
theorem c196tlr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tlr.values = true := by
  decide +kernel
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c196tll c196tlr (by decide +kernel) c196tll_closed c196tlr_closed
theorem c196trl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196trl.values = true := by
  decide +kernel
theorem c196trr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196trr.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c196trl c196trr (by decide +kernel) c196trl_closed c196trr_closed
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 10998245227
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3130c8c313c300310cc70c0cf0330000030000300c0c
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cf0cf80f3333fcf23fcbf320cc8f3233cbff2
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 10950245247
noncomputable def c198tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x4cbb45ad6bd4000000000022810264e02d6bd404cbb402d6bd400264e5ad6bd40000095c1b891c0264e0000bd4000000000001004cbb400000100000090017091c4cbb40016bd40
noncomputable def c198tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x4cbb70000058a0000000170382000005c1b8382000050000058a0265d02d7abd10265d5ad7abd1001325ad7abb9001320000bec10265d00002bd1001325ae0dee1
noncomputable def c198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1314261543865) c198tll c198tlr
noncomputable def c198trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x4cbb75ad6b5ea0265702d6b5ea4cbb702d6b5ea026575ad6b5ea000095ad706ca026570000b5ea0265d02d70a360265d5ad70a360000902d706ca4cbb70016b5ea
noncomputable def c198trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x265d5ad6b85f001320016b85f0265d02d6b85f001325ad6b85f000000000b817000005ae0dc27001325ad707760000002e0748300000837074830265d0000b85f
noncomputable def c198tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1314261501814) c198trl c198trr
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 42180873816622) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x5c1b85ad7002d70001705ae0d5ad6b02d6b0016b0000b00000), (unpackWindows 4 4 5 0x265d001320000900000), c198t⟩
theorem c198tll_closed : every (GhostNGram.checkLocal c198M c198S 3) c198tll.values = true := by
  decide +kernel
theorem c198tlr_closed : every (GhostNGram.checkLocal c198M c198S 3) c198tlr.values = true := by
  decide +kernel
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 3) c198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1314261543865) c198tll c198tlr (by decide +kernel) c198tll_closed c198tlr_closed
theorem c198trl_closed : every (GhostNGram.checkLocal c198M c198S 3) c198trl.values = true := by
  decide +kernel
theorem c198trr_closed : every (GhostNGram.checkLocal c198M c198S 3) c198trr.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 3) c198tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1314261501814) c198trl c198trr (by decide +kernel) c198trl_closed c198trr_closed
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 3) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 42180873816622) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 10953445247
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332333c43032cc0c8c03100000330c000c4c0f1
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333cc0cf0333c0cf3ccccb300eccc3800cf
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 10966245247
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303200cc8c0f1000c70031f03c7330c3cc33c00c00000c00c0cc33f30c
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033cfcf30f3cf3cf3ff3cf0cf3333cf300e30ccbc332033cfccf3
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 10972645247
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc7031ccc70f13c33f0c0000c0cf030031
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff23ccbf3233c8332c0c8c32f0cb332
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c201tll c201tlr
noncomputable def c201trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce3c3bf0e333830ec038c0ef03b30e
noncomputable def c201trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf333fccf0f3c0cfc3cccf3f3cf0cf
noncomputable def c201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c201trl c201trr
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201trl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201trl.values = true := by
  decide +kernel
theorem c201trr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201trr.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c201trl c201trr (by decide +kernel) c201trl_closed c201trr_closed
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 10975845247
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f300e033ccc00f303c4303200000330c000c40332
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 10985445247
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c8f0f1fc3c430323c0c7f03100000330c000c4c0f1
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33c0cf30033cf0cfcccf8f33ecc0fbf03e0ccfbf33e
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 10988645247
noncomputable def c204tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc7031ccc70f13c33f0c0000c0cf030031
noncomputable def c204tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf23fcbff23ccbf32f0c8332ccc8cf2
noncomputable def c204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c204tll c204tlr
noncomputable def c204trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ccffefff80f3fcf8cfe0cfb33e3cfbcfe
noncomputable def c204trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccff3cc0cfc33fccf
noncomputable def c204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c204trl c204trr
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c204t⟩
theorem c204tll_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tll.values = true := by
  decide +kernel
theorem c204tlr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tlr.values = true := by
  decide +kernel
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c204tll c204tlr (by decide +kernel) c204tll_closed c204tlr_closed
theorem c204trl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204trl.values = true := by
  decide +kernel
theorem c204trr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204trr.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c204trl c204trr (by decide +kernel) c204trl_closed c204trr_closed
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 11004645247
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf320cfc8cff10c0c80332000c4c0f100000330c0fc30c3f1
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f3ffe033cc00cf30ffb33fecc0f8c0fecc3f8cffe
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 2) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 2) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 11007845247
noncomputable def c206tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc4031c0c4f0c0000c0cf033f0c
noncomputable def c206tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcbf3233cb332cfc4c320cc8f32
noncomputable def c206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c206tll c206tlr
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3fccf0f3f0cff3cc0cf333f0f33ff80f3fcf833eccf8f3e33f8cf3
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c206t⟩
theorem c206tll_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tll.values = true := by
  decide +kernel
theorem c206tlr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tlr.values = true := by
  decide +kernel
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c206tll c206tlr (by decide +kernel) c206tll_closed c206tlr_closed
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 10953445267
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c332303c80332c00c43032c0cc8f0ccfc333330c00000330cfcc300031
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f00cfccfccf3f3fcfccfcf3ff3cf0cf3f00380cf3f33cc33f3
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 10985445267
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00f80332303c8f032fc3c43032fc0cb30f1fc0c430f1000c400000cc30f0cccc0c4f0f1
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cfcc33cf0cf0033c33f3ccfcc30cffccfb333e3ccfbc33efc0f8033e0ccf80cf3
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 10947053287
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032cc0c80031300c4c00dcc030330c000030000cc003330c
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c00cf3033c0ccf303cc0cf30cccb3332300ccccf3
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 2) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 2) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 10947061287
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb0332f00370031300343032fcc33330c3cc33300c0000330000cc300031
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f00cf3f3cc3cf3cf3cffcf3333cc0cf3c33ccc0f3f0cc8c033f03cfccf3
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 10947069287
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf30033cc0330c0c80332303cc003130037300c0000330000cc330032
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 10947077287
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc33330c3cc33300c000003000cc000330c
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cc8303200cc8c00dc00c4000dc0037c00d
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c212tll c212tlr
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc033ffcf30033f3cf3f33cc3cf33f3cf0cf3f03cc0cf3300cfc332000cf0033303ccccf3
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 10947093287
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc00cf300cc303200cc8c0f300034330c000c73000000003000cc030c00d
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 10947109287
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8c00d0c0cb30320cc33330c000033000cc0300031
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0033cc0cf0333c0cf3cccc8c033303ccccf3
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 10947117287
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3320c0cb3032cc034c00d0c0340032ccc33300c0cc30f0000000330000c0300031
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033c000f3003cc0cf033cc00f3303cc3033cccc8c033cc0ccccf3
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 10947133287
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cc00cf00cc8c033303cc0031300f7300c0000330000cc303032
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 2) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 10947149287
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8c03d0c0cb30320cc33330c000033000cc0300031
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0033cc0cf0333c0cf3cccc8c033303ccccf3
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 2) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 10947157287
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f40031300f4303dfc003300c0000330003c000330c
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff033303cc0cf3300cf3033fc0f4303200cc8f033
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3300), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 10947173287
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300ccf0333cc0033003cc0ccf033f000c3033c00000033000ccc0330c0
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cf4cf3d300f4cc3d00cf73ccc000c73f0cccc303f0ccc3300331
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33333cccc0330c3c83cf2330cc3332ccccb3c32cc0c83c3200cc80f32
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3333c03cf0033cc0cf0333ccc0f30c3cc3f3033ccccf33003ccf0f
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 10947189287
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330c0fc333c0cccf03300c0cc333f00cc3033c00000033000ccc033cc0
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c803320c0cb30320f0c8cc3d30cf40031cc3333ccc300f4cf3d
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf33303cccc33cf3c8c03330ccc30f2cc3c83f32cccc80f32cfcc83cf2
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3cc3cf3033c0ccf3333cc30f33c3cc00f333ccc3f33303c00cf
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 2) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 2) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 2) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 10947197287
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c80031300f7c03d3c033f00c000033000cc030330c
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3c3cff0f3033cc30f3300cfc033303cf30f3
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 10947061347
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3fc8f3233c80f330c83310034f0c0000c0c00c4332
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 10953445367
noncomputable def c223t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0038cf23fc80f30cc833130c8f0c0000c0c00c4f32
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c223t⟩
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  decide +kernel
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 10947093427
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cf30003c30f0f000000c00f003f00
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3203ccc320034c0d3c34332
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 10947101427
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cc80f330c8c0d3c3433200c4c3c3cf3f000003c00f30000d
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 10947117427
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c0f3003c33200c8c323cc8c0d3cf0031f300000f003f0030f0f0d
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 10947173427
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cc80f330c8c3d3cf433203f0c3c3cf3f000003c00f300031
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 10947197427
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cc8f3d30c8f3200c4c3c3cf3f000003c00f300c3d
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 10953445447
noncomputable def c229tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f1f03c4f0f1c03c7c031003c4c0f1c00c7f33c000c7333c00000333c3ccf0c031
noncomputable def c229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f332cccc8f332f0ccb033230cc83332cc0cbfcf10c0cbccf1c33c4ccf13f3c40332
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c229tll c229tlr
noncomputable def c229trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf3333cfccf3033ccf30efcc3b0cf30cc38c30ef0c38030ecc03bf00ec0c3b330e
noncomputable def c229trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33ffccf0f33ccccff333f3ccf0333cc0cff033c00cf3f3cffcf3c033f0ccf
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212211) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c229t⟩
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tll.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlr.values = true := by
  decide +kernel
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trl.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trr.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212211) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 10966245447
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc8c32f0cbcf13cc7f31ffc4c31fcf0031f0f000000f0c3c3cf3c31
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcf033ffce03ccccffc3830e3c3bff2fccbcf2f03bcce
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 10972645447
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf23ccbf32f0c803230c8332f3c7c31fcc4f3c0000c3c00c7ff1
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333c0f3033fccff338f0efc3bc0e0038c0e0c3bfce
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 10975845447
noncomputable def c232tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c4fcf13f0c4f3313fcc43f3c000c43c3c00000303c0ccf0f031
noncomputable def c232tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3cbf3f2fcccbff32fc3c83c32ff0c830323ffc40032fc0c80332
noncomputable def c232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c232tll c232tlr
noncomputable def c232trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf3bffceffc3bf0ceff338330efcc383c0e0c03bf00eff0383f0e
noncomputable def c232trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0033cf0cf3f33cfc0f3cc3cf00f033cc000f0303cff0f
noncomputable def c232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c232trl c232trr
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262130) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c232t⟩
theorem c232tll_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tll.values = true := by
  decide +kernel
theorem c232tlr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tlr.values = true := by
  decide +kernel
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c232tll c232tlr (by decide +kernel) c232tll_closed c232tlr_closed
theorem c232trl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232trl.values = true := by
  decide +kernel
theorem c232trr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232trr.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c232trl c232trr (by decide +kernel) c232trl_closed c232trr_closed
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262130) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 10985445447
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0cbf0f10c0cbf03100000333c000c4f0f1
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33c00cf3c33ff33efc0f8333e3ccf80cf3
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 10988645447
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2fcc8cf20cc8c32f0c8f32f3c7c31fcc4f3c0000c3c00c7ff1
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cffffbf3ef3f833effcbc3e3cf80f3
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 11007845447
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fccbc32ffc4c320ccbc31fcc4f3c0000c3c00c7cf1
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf03cc0cff33ff3ef3f833effcbc3e3cfbffe
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 1) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 10966245467
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333c30ef3cbff203ccf32f0c833200c400030f0f3c30cbf32
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 10969445467
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333c30ef3cbff203ccf32f0c833200c400030f0f3c30cbf32
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part065
