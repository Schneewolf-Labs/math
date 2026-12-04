import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2549M : Machine 4 := unpackMachine4 8969493217
noncomputable def c2549tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0cb3f32003c40f0dcc0c8333133cc4c031000c00c30330c43f31
noncomputable def c2549tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3c3fcf3033ccccf0cf3cfff20c038f3f23f3cb33f2cffc83c0e
noncomputable def c2549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2549tl c2549tr
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2549t⟩
theorem c2549tl_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tl.values = true := by
  decide +kernel
theorem c2549tr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tr.values = true := by
  decide +kernel
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2549tl c2549tr (by decide +kernel) c2549tl_closed c2549tr_closed
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 9353509217
noncomputable def c2550tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3130cc43331cccc4cc31000c00330300c40331
noncomputable def c2550tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc4ccf130fc4c0f10fcc73f31003c40cf1
noncomputable def c2550tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2550tlll c2550tllr
noncomputable def c2550tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f34cccd30f34cf0d33034c30d03c34c0cd
noncomputable def c2550tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccb33320fccb3c32cc0c80c320f0c83332
noncomputable def c2550tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2550tlrl c2550tlrr
noncomputable def c2550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2550tll c2550tlr
noncomputable def c2550trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff20cfcb33f23cfcb3cf2cc3c8f0f20f3c8fcf2
noncomputable def c2550trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc38330eccc383c0e3ffc8300ecc03b3c0e
noncomputable def c2550trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2550trll c2550trlr
noncomputable def c2550trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c00cf3033f3fcecc33b3cceccf3800c3
noncomputable def c2550trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3ccfcf0ff3f33cf00f3cc3cf0cf3c0fcf
noncomputable def c2550trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52431) c2550trrl c2550trrr
noncomputable def c2550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c2550trl c2550trr
noncomputable def c2550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2550tl c2550tr
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2550t⟩
theorem c2550tlll_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tlll.values = true := by
  decide +kernel
theorem c2550tllr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tllr.values = true := by
  decide +kernel
theorem c2550tll_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2550tlll c2550tllr (by decide +kernel) c2550tlll_closed c2550tllr_closed
theorem c2550tlrl_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tlrl.values = true := by
  decide +kernel
theorem c2550tlrr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tlrr.values = true := by
  decide +kernel
theorem c2550tlr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2550tlrl c2550tlrr (by decide +kernel) c2550tlrl_closed c2550tlrr_closed
theorem c2550tl_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2550tll c2550tlr (by decide +kernel) c2550tll_closed c2550tlr_closed
theorem c2550trll_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550trll.values = true := by
  decide +kernel
theorem c2550trlr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550trlr.values = true := by
  decide +kernel
theorem c2550trl_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2550trll c2550trlr (by decide +kernel) c2550trll_closed c2550trlr_closed
theorem c2550trrl_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550trrl.values = true := by
  decide +kernel
theorem c2550trrr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550trrr.values = true := by
  decide +kernel
theorem c2550trr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52431) c2550trrl c2550trrr (by decide +kernel) c2550trrl_closed c2550trrr_closed
theorem c2550tr_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c2550trl c2550trr (by decide +kernel) c2550trl_closed c2550trr_closed
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2550tl c2550tr (by decide +kernel) c2550tl_closed c2550tr_closed
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 9993509217
noncomputable def c2551tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff103cc4cf310fcc4033130cc4c031000c003f0330c43331
noncomputable def c2551tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc830f20cccb33320fccb3032030c8c3cd30334cccd33f373c32
noncomputable def c2551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c2551tll c2551tlr
noncomputable def c2551trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0383c0e0ffcb3ff23ffc833f2ccfcb3cf23c3c83cf23f3c8f3f2
noncomputable def c2551trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcf0ff3cc3cf0cf3c0fcf0333ccccf0ff3800f33033c03cf
noncomputable def c2551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c2551trl c2551trr
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2551t⟩
theorem c2551tll_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tll.values = true := by
  decide +kernel
theorem c2551tlr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tlr.values = true := by
  decide +kernel
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c2551tll c2551tlr (by decide +kernel) c2551tll_closed c2551tlr_closed
theorem c2551trl_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551trl.values = true := by
  decide +kernel
theorem c2551trr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551trr.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c2551trl c2551trr (by decide +kernel) c2551trl_closed c2551trr_closed
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 9353517217
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc8f0f203c373032cf0c8cf310fcc4cc31000c0c0310ccc400f1
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3c3fcf3033ccccf0cf3c300e0f03b3ff2ccfc8f3f23ffc80c03
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 2) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 8969533297
noncomputable def c2553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd0cf733d03c73313cc70f130c4fccc0c4ff000c0cf03330331
noncomputable def c2553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cf3038ff2ffc8cf230cbc32f3cb00f
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2553t⟩
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tl.values = true := by
  decide +kernel
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tr.values = true := by
  decide +kernel
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 8969573217
noncomputable def c2554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3d300f40f3d00fc43331003c40ff10ffc033f003fc00cf0000c030f00f3c0c031
noncomputable def c2554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf0ff38c0cf0f338300e0c33833ce3c3c8cffdcc0c8c3fd333f403fd03ff4fcf2
noncomputable def c2554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2554tl c2554tr
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2554t⟩
theorem c2554tl_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554tl.values = true := by
  decide +kernel
theorem c2554tr_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554tr.values = true := by
  decide +kernel
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 2) c2554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2554tl c2554tr (by decide +kernel) c2554tl_closed c2554tr_closed
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 9353589217
noncomputable def c2555tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc4cff1cfcc400f1033c7333103cc4c031000c00f300ccc43f31
noncomputable def c2555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f2033cb30320c3cb30f2333f4c3fd03cf4cf3d303f4cffd
noncomputable def c2555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2555tll c2555tlr
noncomputable def c2555trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33b3cce3ffc8300e0fc38f3f20ffc833f2cf3c8fcf2ccfcb3ff2
noncomputable def c2555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcfcff3f33cf03f3ccfcf00f3cc3cfcff3803c33033c33cf
noncomputable def c2555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2555trl c2555trr
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2555t⟩
theorem c2555tll_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tll.values = true := by
  decide +kernel
theorem c2555tlr_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tlr.values = true := by
  decide +kernel
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2555tll c2555tlr (by decide +kernel) c2555tll_closed c2555tlr_closed
theorem c2555trl_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555trl.values = true := by
  decide +kernel
theorem c2555trr_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555trr.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2555trl c2555trr (by decide +kernel) c2555trl_closed c2555trr_closed
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 2) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 9993589217
noncomputable def c2556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff4cffd03cf4c0fd333f40f31003c4c031000c00ff00ccc40ff1
noncomputable def c2556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c0fcf0ff3803f33033c3ff20c038fcf23c3c80cf20cfc833ce
noncomputable def c2556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2556tl c2556tr
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2556t⟩
theorem c2556tl_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556tl.values = true := by
  decide +kernel
theorem c2556tr_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556tr.values = true := by
  decide +kernel
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 2) c2556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2556tl c2556tr (by decide +kernel) c2556tl_closed c2556tr_closed
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 10313445257
noncomputable def c2557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332033c4ccf1cc0c800f1000c0030c300c4c0f1
noncomputable def c2557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0330cc0cf0333c330ecccc8300ecc03b330e
noncomputable def c2557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2557tl c2557tr
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2557t⟩
theorem c2557tl_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557tl.values = true := by
  decide +kernel
theorem c2557tr_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557tr.values = true := by
  decide +kernel
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 2) c2557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2557tl c2557tr (by decide +kernel) c2557tl_closed c2557tr_closed
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 10313445277
noncomputable def c2558tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc833320c0c80cf1333c73032003c40031300c400cc000c0030c03330c0f1
noncomputable def c2558tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033c0cc300f0cc0cf0cc3b300e00c38000e003c80cf20c03b330e
noncomputable def c2558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2558tl c2558tr
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2558t⟩
theorem c2558tl_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tl.values = true := by
  decide +kernel
theorem c2558tr_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558tr.values = true := by
  decide +kernel
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 2) c2558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2558tl c2558tr (by decide +kernel) c2558tl_closed c2558tr_closed
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 10313445297
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033c0ccf0030c300e0000c0cc300cc800f1cc0c8030c000c0000c300c43332
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 2) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 10313445337
noncomputable def c2560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccb3332cf0c800f1cc0c8033230cc4c031330c4030c000c00c3003c30cf31
noncomputable def c2560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3c0ccf0330cc0cf3333f3ff20c03b3cf2cfccb30f2ccfc83c0e
noncomputable def c2560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2560tl c2560tr
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2560t⟩
theorem c2560tl_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560tl.values = true := by
  decide +kernel
theorem c2560tr_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560tr.values = true := by
  decide +kernel
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 2) c2560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2560tl c2560tr (by decide +kernel) c2560tl_closed c2560tr_closed
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 10313445357
noncomputable def c2561t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033c0ccf0ccc8300e0330c00f1cc0c8c031000c0030c030c40332
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2561t⟩
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 2) c2561t.values = true := by
  decide +kernel
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 10313445377
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccb3c3200ccb3032003c40032030c8c331300c4cc3100c300030000300c0c03c30cf31
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3333cc3cf3033c00c30330c0ccf0c03b33f2cffcb30f20fccb3f32cf3c83c0e
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 2) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 10313445397
noncomputable def c2563tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc80cf1333c73032300c400f1000c0033000c30c0f1
noncomputable def c2563tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333c0cc33033c0ccf0cc3b330ecccc8300ecc0380c03
noncomputable def c2563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2563tl c2563tr
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2563t⟩
theorem c2563tl_closed : every (GhostNGram.checkLocal c2563M c2563S 2) c2563tl.values = true := by
  decide +kernel
theorem c2563tr_closed : every (GhostNGram.checkLocal c2563M c2563S 2) c2563tr.values = true := by
  decide +kernel
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 2) c2563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2563tl c2563tr (by decide +kernel) c2563tl_closed c2563tr_closed
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 10313445457
noncomputable def c2564tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f1cc3c4c0f1003c700f1f03c7c33c300c7033c000c0033c30cf3c031
noncomputable def c2564tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccb3332c0cc8c332f0ccb3cf1cc0cbccf1c33c4ccf10f3c40332
noncomputable def c2564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2564tll c2564tlr
noncomputable def c2564trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330f0cc30cc3b330e3cc3b030e30c38f00e0c03b300e00c3bc30e
noncomputable def c2564trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3ccfc333ccccff333cc0cff033f3cc3f330c3cc33f30c0ccf
noncomputable def c2564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c2564trl c2564trr
noncomputable def c2564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c2564tl c2564tr
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c2564t⟩
theorem c2564tll_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564tll.values = true := by
  decide +kernel
theorem c2564tlr_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564tlr.values = true := by
  decide +kernel
theorem c2564tl_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2564tll c2564tlr (by decide +kernel) c2564tll_closed c2564tlr_closed
theorem c2564trl_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564trl.values = true := by
  decide +kernel
theorem c2564trr_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564trr.values = true := by
  decide +kernel
theorem c2564tr_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c2564trl c2564trr (by decide +kernel) c2564trl_closed c2564trr_closed
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c2564tl c2564tr (by decide +kernel) c2564tl_closed c2564tr_closed
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 10313445477
noncomputable def c2565tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf32cc0c803320ccc8c031000c0033c03cf000f1
noncomputable def c2565tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf3033c0ccf00f3c300e0f3c833f20ffc80cc3
noncomputable def c2565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2565tl c2565tr
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2565t⟩
theorem c2565tl_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565tl.values = true := by
  decide +kernel
theorem c2565tr_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565tr.values = true := by
  decide +kernel
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 2) c2565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2565tl c2565tr (by decide +kernel) c2565tl_closed c2565tr_closed
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 10313445497
noncomputable def c2566tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f10c3c400f1300c7c031c03c7033c30cf0c03c000c0c03000cf3c33c
noncomputable def c2566tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc8300ef0cc83332cccc80332c0cc8ccf1033c70cf1cc0c8c332
noncomputable def c2566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c2566tll c2566tlr
noncomputable def c2566trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330f0cc3cc00c30c3cc30fc30e0cc3b030e3c038030e30c3b330e
noncomputable def c2566trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33f3ccfc333ccccff333cc0cff033f3cc3f330c3cc33f30c0ccf
noncomputable def c2566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c2566trl c2566trr
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c2566t⟩
theorem c2566tll_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tll.values = true := by
  decide +kernel
theorem c2566tlr_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tlr.values = true := by
  decide +kernel
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c2566tll c2566tlr (by decide +kernel) c2566tll_closed c2566tlr_closed
theorem c2566trl_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566trl.values = true := by
  decide +kernel
theorem c2566trr_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566trr.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c2566trl c2566trr (by decide +kernel) c2566trl_closed c2566trr_closed
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 2) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 10313445557
noncomputable def c2567tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332033c4ccf1cc0c800f1000c0033c300c4c0f1
noncomputable def c2567tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0330cc0cf0333c330ecccc8300ecc03b330e
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2567t⟩
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567tl.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567tr.values = true := by
  decide +kernel
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 2) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 10313445577
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8c031003c73032033f003fc000c0033c003f00ffc
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf00f0c0fc33033c300e033c803f203fc80cc3
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 2) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 10313445597
noncomputable def c2569t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cf0333c33320c0380cc3003c73032000c0033c300c40332
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2569t⟩
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569t.values = true := by
  decide +kernel
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 10377453217
noncomputable def c2570tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc34c30d30fc4c0f100fc4c00d300c40cf0c33c000f0000c30030c03c000f1
noncomputable def c2570tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3333c0cc30f33b3cce3033f300e0c33b333200cc833320c03b30ce
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2570t⟩
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 2) c2570tl.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 2) c2570tr.values = true := by
  decide +kernel
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 2) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 10377493217
noncomputable def c2571tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccb3332cf0c80f0dcc0c80332003c4c33133cc4c031000c00c30330c4030d
noncomputable def c2571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3c0ccf0330cc0cf3333f3ff20c03b3cf2cfccb30f2ccfc83c0e
noncomputable def c2571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2571tl c2571tr
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2571t⟩
theorem c2571tl_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tl.values = true := by
  decide +kernel
theorem c2571tr_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571tr.values = true := by
  decide +kernel
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 2) c2571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2571tl c2571tr (by decide +kernel) c2571tl_closed c2571tr_closed
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 10377573217
noncomputable def c2572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd00cf4c33d03fc400f100fc4c03d0ffc033f003fc00cf0000c030f00f3c0c031
noncomputable def c2572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf0330cc0cf0cf3830ce0f3383fce0cccb303200cc80ffd00ff4c3fd33ff4300e
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2572t⟩
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tl.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572tr.values = true := by
  decide +kernel
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 2) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 10441445217
noncomputable def c2573tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3332333c7303200cc8c0f1000c0c031003c40cf1
noncomputable def c2573tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0330cc0cf0333c330e0c03b300e00c3b330e
noncomputable def c2573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2573tl c2573tr
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2573t⟩
theorem c2573tl_closed : every (GhostNGram.checkLocal c2573M c2573S 2) c2573tl.values = true := by
  decide +kernel
theorem c2573tr_closed : every (GhostNGram.checkLocal c2573M c2573S 2) c2573tr.values = true := by
  decide +kernel
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 2) c2573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2573tl c2573tr (by decide +kernel) c2573tl_closed c2573tr_closed
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 10505445217
noncomputable def c2574tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3c83f32cfcc83332cf0c80332ccccb3032003c4003230cc40030300c4cc3133cc40c32
noncomputable def c2574tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3333cc3cf3033c030f03c3c0ccf0003c00c30330c300eccfcb3ff20f0380c0f
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2574t⟩
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574tl.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574tr.values = true := by
  decide +kernel
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 2) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 10633445217
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x332033c4ccf1cc0c800f1000c00330300c4c0f1
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf0330cc0cf0333c330ecccc8300ecc03b330e
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 10697445217
noncomputable def c2576t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf3033c0ccf0c03830f20f3c80cc30cccb303200cc80331000c0c031003c40f32
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2576t⟩
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 2) c2576t.values = true := by
  decide +kernel
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 10761445217
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c300e0330cc0cfcc0c80332000c0c031003c43332
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 2) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 10825445217
noncomputable def c2578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfccb30f2cccc803320ccc83f32cc0c8cf31003c4cc31000c0c03130cc73c32
noncomputable def c2578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3c0ccf0330cc0cf3333c00030300c300eccfcb3ff20f0380303
noncomputable def c2578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c2578tl c2578tr
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2578t⟩
theorem c2578tl_closed : every (GhostNGram.checkLocal c2578M c2578S 2) c2578tl.values = true := by
  decide +kernel
theorem c2578tr_closed : every (GhostNGram.checkLocal c2578M c2578S 2) c2578tr.values = true := by
  decide +kernel
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 2) c2578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c2578tl c2578tr (by decide +kernel) c2578tl_closed c2578tr_closed
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 10953445257
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc8ccf1cc0c800f1000c0330c300c4c0f1
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333cc0cf0333f330ecccc8300ecc0380cf3
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 2) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 2) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 2) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 10953445277
noncomputable def c2580tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f330f0ccfc330f30c000c0330cccc33f30c
noncomputable def c2580tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c7c0f1033c700f1c00c4c031003c4c0f1
noncomputable def c2580tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c2580tlll c2580tllr
noncomputable def c2580tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0038ccf2f33c8c0f23cccbf332f03c8333230ccbc33200ccbccf10c0cb3032c0ccb3332
noncomputable def c2580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2580tll c2580tlr
noncomputable def c2580trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3cc3cf3cf3ccccf3033cf0cf3f33ccf30e0cc3b330e30c3b300e00c3b030ef0c3bf30e
noncomputable def c2580trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff33f3ccf3f33fcccfc333ccccf0f33fc0cfc033cc0cffcfcc33f3ccfccf3f30033c0ccf
noncomputable def c2580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261363) c2580trl c2580trr
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2580t⟩
theorem c2580tlll_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tlll.values = true := by
  decide +kernel
theorem c2580tllr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tllr.values = true := by
  decide +kernel
theorem c2580tll_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c2580tlll c2580tllr (by decide +kernel) c2580tlll_closed c2580tllr_closed
theorem c2580tlr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tlr.values = true := by
  decide +kernel
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2580tll c2580tlr (by decide +kernel) c2580tll_closed c2580tlr_closed
theorem c2580trl_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580trl.values = true := by
  decide +kernel
theorem c2580trr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580trr.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261363) c2580trl c2580trr (by decide +kernel) c2580trl_closed c2580trr_closed
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 2) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 10953445337
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccb3332cf0c800f1cc0c8033230cc4c031330c4330c000c00c0c0fc30cf31
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3c0ccf033ccc0cf3333f3ff20c03b3cf2cfccb30f2ccfc83c0e
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 2) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 10953445377
noncomputable def c2582tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333203cc800f1cc0c80332300c40331000c0330c0fc300f31
noncomputable def c2582tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cc0cf0333c03cf0c0380c0e0f3c833f20ffc80cf3
noncomputable def c2582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2582tl c2582tr
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2582t⟩
theorem c2582tl_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tl.values = true := by
  decide +kernel
theorem c2582tr_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582tr.values = true := by
  decide +kernel
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 2) c2582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2582tl c2582tr (by decide +kernel) c2582tl_closed c2582tr_closed
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 10953445397
noncomputable def c2583tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc803320cccb3032003c40032cf0c8c331300c4cc310cc3000300c0303c0c0fc30cf31
noncomputable def c2583tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3ccccf30f3cc0cf0003c0c0f0333c00f30c0383c0eccfcb3f32cc3cb3cf2cffc80cf3
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2583t⟩
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583tl.values = true := by
  decide +kernel
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583tr.values = true := by
  decide +kernel
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 2) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 10953445457
noncomputable def c2584tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c40cf1f03c700f1303c4f0f1f00c7f33c300c7333c000c0333c3ccf000f1
noncomputable def c2584tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf332fccc8333230ccbc332ccccb303200cc8fcf1333c7ccf1ff3c70332
noncomputable def c2584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c2584tll c2584tlr
noncomputable def c2584trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333cfccf3033ccf30efcc3b0cf30cc38c30ef0c38030ecc03bf00ec0c3b330e
noncomputable def c2584trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33c3ccf3333fcccfcf33fc0cf0333ffcf3cf3ccfcf33033f0ccf
noncomputable def c2584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c2584trl c2584trr
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2584t⟩
theorem c2584tll_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tll.values = true := by
  decide +kernel
theorem c2584tlr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tlr.values = true := by
  decide +kernel
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c2584tll c2584tlr (by decide +kernel) c2584tll_closed c2584tlr_closed
theorem c2584trl_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584trl.values = true := by
  decide +kernel
theorem c2584trr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584trr.values = true := by
  decide +kernel
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c2584trl c2584trr (by decide +kernel) c2584trl_closed c2584trr_closed
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 2) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 10953445597
noncomputable def c2585t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cf0333c33320c0380cf3003c73032000c0333c300c40332
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2585t⟩
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 2) c2585t.values = true := by
  decide +kernel
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 11017453217
noncomputable def c2586tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc031c33c0ccf0f33c0c0f0000c30030c03c3c0f0
noncomputable def c2586tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc4ccf1f33c40cf1c03c4c0f1f03c70cf1
noncomputable def c2586tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2586tlll c2586tllr
noncomputable def c2586tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330df0034c30df0c37f3f10cfc733f13cfc4c00d
noncomputable def c2586tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc8c332f0cc803323cc37f30dcc0cb0332
noncomputable def c2586tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c2586tlrl c2586tlrr
noncomputable def c2586tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c2586tll c2586tlr
noncomputable def c2586trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ec0c38c30ef0c3b300e3cccbf3320c038030e
noncomputable def c2586trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff33b3cce3f338f0ce3cc3bf30ecc33bf0ce
noncomputable def c2586trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2586trll c2586trlr
noncomputable def c2586trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033cfcf3ff3cc3cf3c33ccccf3f33cf3cf3
noncomputable def c2586trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff33f3ccf3f33fcccf0333f0ccf3333c3ccf
noncomputable def c2586trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245967) c2586trrl c2586trrr
noncomputable def c2586tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c2586trl c2586trr
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2586t⟩
theorem c2586tlll_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tlll.values = true := by
  decide +kernel
theorem c2586tllr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tllr.values = true := by
  decide +kernel
theorem c2586tll_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2586tlll c2586tllr (by decide +kernel) c2586tlll_closed c2586tllr_closed
theorem c2586tlrl_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tlrl.values = true := by
  decide +kernel
theorem c2586tlrr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tlrr.values = true := by
  decide +kernel
theorem c2586tlr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c2586tlrl c2586tlrr (by decide +kernel) c2586tlrl_closed c2586tlrr_closed
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c2586tll c2586tlr (by decide +kernel) c2586tll_closed c2586tlr_closed
theorem c2586trll_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586trll.values = true := by
  decide +kernel
theorem c2586trlr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586trlr.values = true := by
  decide +kernel
theorem c2586trl_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2586trll c2586trlr (by decide +kernel) c2586trll_closed c2586trlr_closed
theorem c2586trrl_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586trrl.values = true := by
  decide +kernel
theorem c2586trrr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586trrr.values = true := by
  decide +kernel
theorem c2586trr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245967) c2586trrl c2586trrr (by decide +kernel) c2586trrl_closed c2586trrr_closed
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c2586trl c2586trr (by decide +kernel) c2586trl_closed c2586trr_closed
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 2) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 11081445217
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccb303200cc8c0f1000c0c031003c4ccf1
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3333cc0cf0333f330e0c03b300e0cc380cf3
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 11145445217
noncomputable def c2588tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f20f3c803320ccc80f3203cc400f1000c0c03100cc73032
noncomputable def c2588tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cc0cf0333c03cf033cc330f0ffc8300e030383f0f
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2588t⟩
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588tl.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588tr.values = true := by
  decide +kernel
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 11273461217
noncomputable def c2589tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x2a26874219505a95c0001e5417257000079504014c8501e22500001765f3854532242141a1d00001765354e400000000c5010053000001405c95c000005010001505d97cc00000000003000000101c90c00000e417653280005505d97cc000001c90c501
noncomputable def c2589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x4214070214c1400001c0a5705000007020153214178995532242141a5d00e2a14178994000e41764a7d00001765f3955a95c850865417257214219504a89a850865416a57074219505c95c1d0865413226a14219504e2a242141a5d
noncomputable def c2589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 220564237608257) c2589tll c2589tlr
noncomputable def c2589trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x2572542141c8695c9401d0721a26a542141c8695c95085085ca57250074217289a95085085ca26a500741c8654c8908505da8e2a24214176a14c8908505da80005007421320001501c9303a572500001c1e0005505d9313a26a500742172
noncomputable def c2589trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1c95c850850973226a1421425da95c85085097725707421425cc89a1d0850976a5707421425ca89a85085097015321417662c038a8505d98b005321417662dc95c0001d017005300007405da95c0001d017000007421405ca89a1d085097
noncomputable def c2589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2231486723) c2589trl c2589trr
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21474839566) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 6 0x8508474214176614174214001d04072614070001c0000), (unpackWindows 16 3 6 0x95c9626a554c88532238a89c95c6a570c89a2a268001500038054c00530038a000140000), c2589t⟩
theorem c2589tll_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tll.values = true := by
  decide +kernel
theorem c2589tlr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tlr.values = true := by
  decide +kernel
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 220564237608257) c2589tll c2589tlr (by decide +kernel) c2589tll_closed c2589tlr_closed
theorem c2589trl_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589trl.values = true := by
  decide +kernel
theorem c2589trr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589trr.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2231486723) c2589trl c2589trr (by decide +kernel) c2589trl_closed c2589trr_closed
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21474839566) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 11273469217
noncomputable def c2590tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15aa1dd9eb956a8001fae69da0007eb90155971f4940001d23281000199dd85400066778b1a7680000a04008bb33ba801540000a04002bb33ba80000000060000038e91800018ecceea00000003281
noncomputable def c2590tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd53a000287bb4e8000a1e000a000143bb4280003820000ecb8e08002b8e950e045597675341151dd9d4d03159767534000667764556a99767ae69da65d9eb903147767534aa28000382
noncomputable def c2590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2876048776889) c2590tll c2590tlr
noncomputable def c2590trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd53a03ba99bb4e80eea6662b403ba9980063b3355e0022eccd57a2ad00eea66d53aecbb3498ad3b2ecd28ab4ecbb34bb4e80eecd2000a03bb2ab54e80eecd22ab4ecbb34bb4ebb2ecd2
noncomputable def c2590trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x56a99765dde9da65d977756a87765ddc0c565d99eb045597667ae9da1dd977700007765c5c0550007717a768001dc5fb4ebb2ea668ab4ecba99b54ebb2ea660001971d20c05565d99eb
noncomputable def c2590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1695768832614) c2590trl c2590trr
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733696158238) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65d93bb2eccdd9700ee71d3971c0038000), (unpackWindows 14 3 5 0x3b4eea9d8ab4c568aad53b456a80044006022a031402a80028000), c2590t⟩
theorem c2590tll_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tll.values = true := by
  decide +kernel
theorem c2590tlr_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tlr.values = true := by
  decide +kernel
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2876048776889) c2590tll c2590tlr (by decide +kernel) c2590tll_closed c2590tlr_closed
theorem c2590trl_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590trl.values = true := by
  decide +kernel
theorem c2590trr_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590trr.values = true := by
  decide +kernel
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1695768832614) c2590trl c2590trr (by decide +kernel) c2590trl_closed c2590trr_closed
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 2) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733696158238) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 11273493217
noncomputable def c2591tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd03334ccf1303c40cf103fc403f0300c43330000c00330cccc000f1
noncomputable def c2591tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccf3333c0cf3ccc3833ce3033c300ecc0383332cc0c80332cccc8330e
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 4 3 2 0xcc3300), c2591t⟩
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591tl.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591tr.values = true := by
  decide +kernel
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 2) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
