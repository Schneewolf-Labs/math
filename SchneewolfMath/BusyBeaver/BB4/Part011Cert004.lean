import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c135M : Machine 4 := unpackMachine4 1157033227
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xdc034c010007001f00700c3030c0000030000033c0c
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc033333bccec0cfcf2033b0f2c0c80f233cb0ce
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 1160233227
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340323007c010037c0c0004c0000030003033001
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f338033c0cc0cec338cf203cb0f2f3c8cce
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 1163433227
noncomputable def c137tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c800d3007c01c037c0c0004c0000030003033001
noncomputable def c137tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cc033333bccec0cf00e033bcf2c3c8cf2003b0ce
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c137t⟩
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tl.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 1) c137tr.values = true := by
  decide +kernel
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1173033227
noncomputable def c138tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3000f0033c0000c03300000000c0000c000cc00
noncomputable def c138tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300400010c004300cccc0030c0cc3003c0c
noncomputable def c138tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13056) c138tll c138tlr
noncomputable def c138trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3230c340032300c8cc0d00034c00d03034030d
noncomputable def c138trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3033030cc00ce00cc8c332003c80033
noncomputable def c138tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c138trl c138trr
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c138t⟩
theorem c138tll_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tll.values = true := by
  decide +kernel
theorem c138tlr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tlr.values = true := by
  decide +kernel
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13056) c138tll c138tlr (by decide +kernel) c138tll_closed c138tlr_closed
theorem c138trl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138trl.values = true := by
  decide +kernel
theorem c138trr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138trr.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c138trl c138trr (by decide +kernel) c138trl_closed c138trr_closed
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1176233227
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cc00ce000ccc032300340032003c80301000043001cc00000003000030000c030000d
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 1179433227
noncomputable def c140tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c003c00cf003300000000c0000c000cc00
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00400010c004300cccc0030c0cc3003c0c
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13056) c140tll c140tlr
noncomputable def c140trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c80032300c8030d300340c0d33034c30d
noncomputable def c140trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cc3033030cc00ce00cc8c332003c80033
noncomputable def c140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c140trl c140trr
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c140t⟩
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tll.values = true := by
  decide +kernel
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13056) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140trl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trl.values = true := by
  decide +kernel
theorem c140trr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trr.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c140trl c140trr (by decide +kernel) c140trl_closed c140trr_closed
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 1182633227
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x343301ccc043001ccc300001cc007300c33300300ccc000000030000300030300330c
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccccc03330cccc3033333380033cc0ccc0ce333c800ce303c80032300c800f2033c80cce
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1189033227
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0340323007c010037c0c0004c0000030003033001
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f3f8033c0cc0fec3f8cf203cb0f2f3c8cfe
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1205033227
noncomputable def c143tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x70026a05478e2c0000208000046957582c00049a55d60b0738b000008080000000000800010b0000020000001a55d0801138b00000820
noncomputable def c143tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x11a55d3180461e0086a05449878021a815042de0086a05448b44021a815046110086a05449844021a815122de0086a054
noncomputable def c143tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73465424420948) c143tlll c143tllr
noncomputable def c143tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x49821a55e740042c869579d0048b21a55e7400460869579d0b7a00002166800780000259a0b4600002166861180000859a187a000021668
noncomputable def c143tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x61e38000868b5844e00021a2d2de38000868b401ce00021a2d0000157421004000055d3121100010000268b4b44e00021a2d
noncomputable def c143tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 33793) c143tlrl c143tlrr
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 79076740192) c143tll c143tlr
noncomputable def c143trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1261e00858e8110b7802163a0522de00858e811187802163a04461100858e810001c00963a0442d100858e8148b4402163a05261100858e81
noncomputable def c143trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x126086957518048b21a55d460046086957518001269574b320001000002c28000469574b0a0000086957478010b21a55d46
noncomputable def c143trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 161826562) c143trll c143trlr
noncomputable def c143trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2695130122c869545e8011821a5517a01260869545e9878e00020b5a2d13800082d69844e00020b5a2de3800082d68010b21a5517a
noncomputable def c143trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x49878021a54ed22de0086953b11878021a54ed26110086953b10b44021a54ed22d10086953b11844021a54ec42de0086953b
noncomputable def c143trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30073591099) c143trrl c143trrr
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1984274926426) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1439896137) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x1a55d00868009a21a540008000080000), (unpackWindows 21 3 6 0x1261e1187922de10b78049800460001249844461148b4442d161e38b78e61138b44e00738048b0042c0007000100000), c143t⟩
theorem c143tlll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlll.values = true := by
  decide +kernel
theorem c143tllr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tllr.values = true := by
  decide +kernel
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73465424420948) c143tlll c143tllr (by decide +kernel) c143tlll_closed c143tllr_closed
theorem c143tlrl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlrl.values = true := by
  decide +kernel
theorem c143tlrr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlrr.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 33793) c143tlrl c143tlrr (by decide +kernel) c143tlrl_closed c143tlrr_closed
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 79076740192) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trll.values = true := by
  decide +kernel
theorem c143trlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trlr.values = true := by
  decide +kernel
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 161826562) c143trll c143trlr (by decide +kernel) c143trll_closed c143trlr_closed
theorem c143trrl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trrl.values = true := by
  decide +kernel
theorem c143trrr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trrr.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30073591099) c143trrl c143trrr (by decide +kernel) c143trrl_closed c143trrr_closed
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1984274926426) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1439896137) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1208233227
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cc00fe000ccc032300340032003c803c1000043001cc00000003000030000c030000d
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1211433227
noncomputable def c145tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333c0c03330cc003300c00030003000c0c
noncomputable def c145tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc034c01f00400dff300010f333cc3f33001
noncomputable def c145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c145tll c145tlr
noncomputable def c145trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb3f23fcbff233cbcf2c0c80f2c3c83f2
noncomputable def c145trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33cff8ffe33fbcfe0ffbffe
noncomputable def c145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c145trl c145trr
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c145t⟩
theorem c145tll_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tll.values = true := by
  decide +kernel
theorem c145tlr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tlr.values = true := by
  decide +kernel
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c145tll c145tlr (by decide +kernel) c145tll_closed c145tlr_closed
theorem c145trl_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trl.values = true := by
  decide +kernel
theorem c145trr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145trr.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 1) c145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c145trl c145trr (by decide +kernel) c145trl_closed c145trr_closed
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
