import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c146M : Machine 4 := unpackMachine4 1214633227
noncomputable def c146tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3fb9b9efd323ee6e7bf4c3fa3b9efd323e8ee7bf4ce7a3b9efd30003e2bbf248b9a00014a0ee68000508000000004000468000100000fb9efc938e68000528
noncomputable def c146tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3fb80563d523ee0158f543fa20563d523e88158f54e7a20563d523ee62bbf4ce7b98aefd339e8e2bbf4c3fa38aefd323e8e2bbf4c3fb98aefd300038058f54
noncomputable def c146tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3981013663564) c146tlll c146tllr
noncomputable def c146tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf47cac579b3dcf2b15e6cf47d5dcf9b3dcf5773e6c01fcac579b3d1f4f73e6cf73d3dcf9b3dcf000ab6001fc000ad83d1f000ab6001fd3dcf9b007f5773e6c
noncomputable def c146tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe7b80559de40004f69382e7a20559de4fee01567798fb80559de400380567793fa20559de7d17000ac350008000b0d4077000ac35f71c002b0d63e88156779
noncomputable def c146tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8705) c146tlrl c146tlrr
noncomputable def c146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3980899225428) c146tll c146tlr
noncomputable def c146trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf73d5dcf71807f2b15dc6f73d3dcf71807f5773dc6f47d5dcf7180002b15d9e01fd3dcf7180004f73d9e00002c54e08002000068a00015dcf67bd1f4f73dc6
noncomputable def c146trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1fcac563cbd1f2b158f201fd5dce3cbd1f57738f2f73d5dce3c807f4f738f2f47d3dce3cbd17000a6daf73cac5771807700026daf71c0029b6bdcf4f738f2
noncomputable def c146trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4200254758342) c146trll c146trlr
noncomputable def c146trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfb9ee7ecfe8ee7b9fb3fb80562aee3ee0158abbe7b80562aecfe88158abb8fa20562aec0000058a930001b9ed20c00062bb483000e0562aef9e88158abb
noncomputable def c146trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23ee62bb9fbe7b98aee7ee3e8e2bb9fbe7a38aee7ecfee62bb9fbe7b9b9ee7ec003e2bb9fbe7a3b9ee7ecfee6e7b9fb8fb9b9ee7ecfe8e2bb9fb
noncomputable def c146trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2467708779003) c146trrl c146trrr
noncomputable def c146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4247499397362) c146trl c146trr
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91657090) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x315dee7b02b0016158ad7739ee600280010000), (unpackWindows 15 3 5 0x1ee7bd1f00fee7b91f70fee73d18fa27f47dc77a2e01dc001c0020000), c146t⟩
theorem c146tlll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlll.values = true := by
  decide +kernel
theorem c146tllr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tllr.values = true := by
  decide +kernel
theorem c146tll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3981013663564) c146tlll c146tllr (by decide +kernel) c146tlll_closed c146tllr_closed
theorem c146tlrl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlrl.values = true := by
  decide +kernel
theorem c146tlrr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlrr.values = true := by
  decide +kernel
theorem c146tlr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8705) c146tlrl c146tlrr (by decide +kernel) c146tlrl_closed c146tlrr_closed
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3980899225428) c146tll c146tlr (by decide +kernel) c146tll_closed c146tlr_closed
theorem c146trll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trll.values = true := by
  decide +kernel
theorem c146trlr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trlr.values = true := by
  decide +kernel
theorem c146trl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4200254758342) c146trll c146trlr (by decide +kernel) c146trll_closed c146trlr_closed
theorem c146trrl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trrl.values = true := by
  decide +kernel
theorem c146trrr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trrr.values = true := by
  decide +kernel
theorem c146trr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2467708779003) c146trrl c146trrr (by decide +kernel) c146trrl_closed c146trrr_closed
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4247499397362) c146trl c146trr (by decide +kernel) c146trl_closed c146trr_closed
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91657090) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1153833247
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3000d000cbc001c0004c00100034f00cfc030300c000003000cc0300001
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300cfc033fc3c80033c00cc30f2cc3c8c0f2003cb00f2f03c8f0f2
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 1157033267
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c00400dc034c0cf03000c0000c00c030001
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcce00cf033033b0cec3c8cf2f3c8cce
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1160233267
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203c800dc034032f0300010000c003033001
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33c338cce33cbcf2033bcce
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1163433267
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c034032c0c8001c004c0c0000c00f03000d
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcce00cf033033b0cef3c800ec038cce
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1173033267
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300340c01000343c0ccc300300c00007330000c0033000f00000000c0033000cf00030c0
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c330c0cc0c3300338c332003c80033330c8c032030c8c30d33034030d000c80332
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 1176233267
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3033003c80032300c800ce00034000100c0730000000030000c030c00d
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 1179433267
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0d00034c00d0f03330c00c0300001ccc033c000cc0330000000030000f00030c0
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc3c33000cc00f200338303300cc80c32330c8003200c34c30d300c8c332
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 1182633267
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032003c8c00d00004000d000cb300c0cc3330000000030000c033330c
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccf33330c0cf303300ccc0cce3333800ce033c8ccf2303380033
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 1189033267
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303203c800dc034032f0300010000c003033001
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33c3f8cfe33cbcf203fbcfe
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 1205033267
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3003300ccc003c00000003000cc0033c00
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300340f010003430cc00f00300c0f0300001
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209088) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc80c32330c8003233034030d30c34c032
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3033030cc00fe00fc8c03e330f80033
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0x3300), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209088) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1208233267
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3033003c80032300c800fe00034000100f0730000000030000c030c00d
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 1211433267
noncomputable def c158tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33ccc3f33c0c0000c003030ccc
noncomputable def c158tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f2c3c8032c00400dc037032
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c158tll c158tlr
noncomputable def c158trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80fec3fbff20fcb3f23fcb03e
noncomputable def c158trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cfffe0ffb3fe3ff8033
noncomputable def c158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c158trl c158trr
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c158t⟩
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tll.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tlr.values = true := by
  decide +kernel
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158trl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158trl.values = true := by
  decide +kernel
theorem c158trr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158trr.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c158trl c158trr (by decide +kernel) c158trl_closed c158trr_closed
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 1214633267
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c800f200034c00d000c833cc0ff3330000000030000c0300001
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc303300fcc33f303ff8cffe003f8c0fe30ff80033
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 17793833387
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c003030c0d
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 2433833427
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 3713833427
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 4993833427
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 6273833427
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 8833833427
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 10113833427
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 11393833427
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 12673833427
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33003cc0d00c80f230f00010000c00f00000d
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 15233833427
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0d00c80f230f00010000c00f00000d
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 17793833427
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f00c8c3203c80010037c000000c0030f0c0d
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 21633833427
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0320034c0d03c8c3c0007c000000c000300301
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 24193833427
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300fcc0d00c80f230f00010000c00f00000d
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 25473833427
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0340320037ffc0004c0df3f3c3c33f3c000000c0030f0ffc
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc03f30fc0f30fc80330fcfc3f
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1157033447
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d00cbc01c004c010034c3cf0f003c0000c00c0f0001
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f338033c0cc0cec338cf203cb0f2f3c8cce
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 1160233447
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbc01003700df0f00010000c0030f3001
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfcce00cf033033b0cec3c8cf2f3c8cce
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 1163433447
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f2003700d00c8001c004c3c0000c00f0f3c01
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f338033c0cc0cec33800e33cbcf2c038cce
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 1173033447
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30400013c004303c000003000cc000033c
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cc30ce000cc00f2f00340032f00c8c00e
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
