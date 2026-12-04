import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c2690M : Machine 4 := unpackMachine4 15419639217
noncomputable def c2690tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3cea001677400396ef9c5000efbbe714000000328100000000600eb48000281acda0000a040038003595
noncomputable def c2690tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfbbe2780005df138200005bbe27ab3abeef9dd3cea5bbe776b3a96ef9dd3ceafbbe7740000065382
noncomputable def c2690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2970640996829) c2690tll c2690tlr
noncomputable def c2690trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e65bbef58f3addf77ceaceb77ddf3ab3a80b77ce000e02ddeba7598005bb63cea02ddf38003ddf77ce
noncomputable def c2690trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9d6777deafe75980b7abf01e777deafe759800069701e6fbbef5a759beefbd601d6000123c07980b7abf
noncomputable def c2690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2704108616662) c2690trl c2690trr
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31541189542) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x177dc05bbeef2dde00140018000), (unpackWindows 7 3 5 0x159d4f3aceb301e603ac0038000), c2690t⟩
theorem c2690tll_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tll.values = true := by
  decide +kernel
theorem c2690tlr_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tlr.values = true := by
  decide +kernel
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2970640996829) c2690tll c2690tlr (by decide +kernel) c2690tll_closed c2690tlr_closed
theorem c2690trl_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690trl.values = true := by
  decide +kernel
theorem c2690trr_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690trr.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2704108616662) c2690trl c2690trr (by decide +kernel) c2690trl_closed c2690trr_closed
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31541189542) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 15422839217
noncomputable def c2691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fbc3f0fffcfd0fc80f100c3c3133f4cfe
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2691t⟩
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 1) c2691t.values = true := by
  decide +kernel
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 16645239237
noncomputable def c2692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f333bcce3fc83f2cfcbff2f3f70f133f7c3100c300c03c7c32
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2692t⟩
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 1) c2692t.values = true := by
  decide +kernel
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 16645239277
noncomputable def c2693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f133f7cfd30c7c3100c000cc0300f1
noncomputable def c2693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc338ccef33bff20fcb3f23fc80ce
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2693t⟩
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tl.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tr.values = true := by
  decide +kernel
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 16645239337
noncomputable def c2694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff338c3f0fcbcfdf0c8cce03f7c3103c7c3000c0c30c030cfd
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2694t⟩
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  decide +kernel
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 16645239377
noncomputable def c2695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccef0ffc320fc8cce03c4cfd00c300cf0c4c32
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2695t⟩
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  decide +kernel
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 16645239437
noncomputable def c2696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f7c3100c0c30c0f00f1
noncomputable def c2696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bcce30fcff2f0c83f2cfcbff2
noncomputable def c2696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2696tl c2696tr
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2696t⟩
theorem c2696tl_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tl.values = true := by
  decide +kernel
theorem c2696tr_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tr.values = true := by
  decide +kernel
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2696tl c2696tr (by decide +kernel) c2696tl_closed c2696tr_closed
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 16645239457
noncomputable def c2697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c003cc0f3c31
noncomputable def c2697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc338ccef33bff20fcb3f23fc80ce
noncomputable def c2697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2697tl c2697tr
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2697t⟩
theorem c2697tl_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tl.values = true := by
  decide +kernel
theorem c2697tr_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tr.values = true := by
  decide +kernel
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2697tl c2697tr (by decide +kernel) c2697tl_closed c2697tr_closed
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 16645239477
noncomputable def c2698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcccef338ff20fcb3f2ffc8c3233f7cfd03c4030c0f3c31c3c7c32
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2698t⟩
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  decide +kernel
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 16645239537
noncomputable def c2699tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f0ff0ffc3cf000c303033c03f0
noncomputable def c2699tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c7c31c3f03fccff00f1
noncomputable def c2699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2699tll c2699tlr
noncomputable def c2699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3f3f3bfce33ffccef038ccef0c83fd3ff7ffd0fc83ce
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2699t⟩
theorem c2699tll_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tll.values = true := by
  decide +kernel
theorem c2699tlr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tlr.values = true := by
  decide +kernel
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2699tll c2699tlr (by decide +kernel) c2699tll_closed c2699tlr_closed
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tr.values = true := by
  decide +kernel
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 16645239557
noncomputable def c2700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f13fc4cf1f0c40f1f3c70fc0ff303c00c303003f33fc
noncomputable def c2700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffffce0f38fcef0ffc0e333bc3233f4ffd0fcbcce
noncomputable def c2700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2700tl c2700tr
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2700t⟩
theorem c2700tl_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tl.values = true := by
  decide +kernel
theorem c2700tr_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tr.values = true := by
  decide +kernel
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2700tl c2700tr (by decide +kernel) c2700tl_closed c2700tr_closed
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 16712439217
noncomputable def c2701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfdf0cb0fdc0f40fd33f70f133c7c3100c303003c7cf1
noncomputable def c2701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f3f3bfce300fcce0f3bff2cfc8ff2333b3ce
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2701t⟩
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tl.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701tr.values = true := by
  decide +kernel
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 1) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 17352439217
noncomputable def c2702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f703d33f40f100c3c30f0c70f1
noncomputable def c2702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcce30cfff20fcb3f23fc8cce
noncomputable def c2702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2702tl c2702tr
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2702t⟩
theorem c2702tl_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tl.values = true := by
  decide +kernel
theorem c2702tr_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tr.values = true := by
  decide +kernel
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2702tl c2702tr (by decide +kernel) c2702tl_closed c2702tr_closed
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 16651639217
noncomputable def c2703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbcfd00cbc3203c70f100c0c31f0c4cfd
noncomputable def c2703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc338ccef33b00e3fcbff200380ce
noncomputable def c2703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2703tl c2703tr
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2703t⟩
theorem c2703tl_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tl.values = true := by
  decide +kernel
theorem c2703tr_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tr.values = true := by
  decide +kernel
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2703tl c2703tr (by decide +kernel) c2703tl_closed c2703tr_closed
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 16654839217
noncomputable def c2704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffccec0ffff2cfc8ff2333bc32f3f4c32c3c4030f0c40f133f43f2
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2704t⟩
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  decide +kernel
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 16661239237
noncomputable def c2705tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f03c0ccf0f33c3cf30000c3c03003cc0c0f0
noncomputable def c2705tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cfc030fc0cff033cff0f0fc00ff033fc0f00c
noncomputable def c2705tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c2705tlll c2705tllr
noncomputable def c2705tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f1fc0c400f13c3c4ff0cfcc300f0c0fc33ff0c
noncomputable def c2705tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc40ff10ffc4f3f13f3c7fcf10cfc7f3f1
noncomputable def c2705tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2705tlrl c2705tlrr
noncomputable def c2705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c2705tll c2705tlr
noncomputable def c2705trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f032fcff43ffdffff7fcfd0c3f7f0fd0f3f433fd
noncomputable def c2705trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff338f0cefc33bf00efcfc80ff2fffcbff0e
noncomputable def c2705trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2705trll c2705trlr
noncomputable def c2705trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff3ffff38f03ffc0fc3fce3cf3bf3ce03f38ffce
noncomputable def c2705trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffff3ff3fffffcff3c3fff0ff3f3fcf3ff
noncomputable def c2705trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261951) c2705trrl c2705trrr
noncomputable def c2705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c2705trl c2705trr
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c2705t⟩
theorem c2705tlll_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tlll.values = true := by
  decide +kernel
theorem c2705tllr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tllr.values = true := by
  decide +kernel
theorem c2705tll_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c2705tlll c2705tllr (by decide +kernel) c2705tlll_closed c2705tllr_closed
theorem c2705tlrl_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tlrl.values = true := by
  decide +kernel
theorem c2705tlrr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tlrr.values = true := by
  decide +kernel
theorem c2705tlr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2705tlrl c2705tlrr (by decide +kernel) c2705tlrl_closed c2705tlrr_closed
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c2705tll c2705tlr (by decide +kernel) c2705tll_closed c2705tlr_closed
theorem c2705trll_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705trll.values = true := by
  decide +kernel
theorem c2705trlr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705trlr.values = true := by
  decide +kernel
theorem c2705trl_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2705trll c2705trlr (by decide +kernel) c2705trll_closed c2705trlr_closed
theorem c2705trrl_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705trrl.values = true := by
  decide +kernel
theorem c2705trrr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705trrr.values = true := by
  decide +kernel
theorem c2705trr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261951) c2705trrl c2705trrr (by decide +kernel) c2705trrl_closed c2705trrr_closed
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c2705trl c2705trr (by decide +kernel) c2705trl_closed c2705trr_closed
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 16661239257
noncomputable def c2706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcccef338ff2f0c83f2ffc8cfd03c70f1fc300300c30f0cf0c7cfd
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2706t⟩
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  decide +kernel
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 16661239337
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4243281000e000de54003ae9683c7a4e0000a04000000328101de02d2c90077d974b24000000006000005a1218000014b42470003969683c
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1df684923cef4d2cba363bd34b41b28077800048f00000194e0800048653827a5a5a59705e96ae965c13bd20000e08ef48005a1e
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1009006485) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xba58b4b59740169684a96852cb000b090c0018000), (unpackWindows 4 3 5 0x1de77a40038000), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1009006485) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 16661239437
noncomputable def c2708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cfd3cf3f3cf0c4c3cf0f0cf000c3c30f3c033c
noncomputable def c2708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcccef33bc3ff0c83f20ff4ffdfff7c0e
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2708t⟩
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tl.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tr.values = true := by
  decide +kernel
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 16661239457
noncomputable def c2709tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3f0310fcf3f33c03cf0ff3c0ccf0fc3cff0f0f03c000c00f30fc0f0f33c
noncomputable def c2709tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f7f0fd3ffc7f3f10ffc7fff10cfc4fcf1ff3c7f0f1003c4f0f1033c4f3f1
noncomputable def c2709tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c2709tll c2709tlr
noncomputable def c2709trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff33833cefc33bff0e3c338fccefffc803f2fcfcbfffdff3f7f3fdfc0cbf00e
noncomputable def c2709trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3ffffffff0ff3fcffff3fff3ffffce3c0fc3fcefcf380fce3ff3bf03f
noncomputable def c2709tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c2709trl c2709trr
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c2709t⟩
theorem c2709tll_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tll.values = true := by
  decide +kernel
theorem c2709tlr_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tlr.values = true := by
  decide +kernel
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c2709tll c2709tlr (by decide +kernel) c2709tll_closed c2709tlr_closed
theorem c2709trl_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709trl.values = true := by
  decide +kernel
theorem c2709trr_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709trr.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c2709trl c2709trr (by decide +kernel) c2709trl_closed c2709trr_closed
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 16661239537
noncomputable def c2710tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04003bd557b4000e5955ed1a93800028100012abe270076d5eaaa40000000060000055f11800000aabe27007680b2aa4
noncomputable def c2710tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db57c523ced4aaaf5463b532abd518076800048f00000194e080004465382000e000da54003be236953b520000e08ed4800591e
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65155713) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x5955eaa80b2abe32abd557d5ea000af88c0018000), (unpackWindows 4 3 5 0x1da76a40038000), c2710t⟩
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710tl.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710tr.values = true := by
  decide +kernel
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65155713) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 16667639217
noncomputable def c2711tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x194e08003b2318b9000f18c62e4eb48000382000e000d654003ba4c8b90000000060169380002810000000ca04003c9918b9
noncomputable def c2711tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d6000123c000463171e01d602ba49800395d262e0000e931c78000499171e0000c8b8e08000462e3823ad20015c78000323171e
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77128578) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x15d28c62c8c64c880ae749800140018000), (unpackWindows 4 3 5 0x1d675a40038000), c2711t⟩
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711tl.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711tr.values = true := by
  decide +kernel
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77128578) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 16734839217
noncomputable def c2712tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c43f000c303003c3c31
noncomputable def c2712tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbc3233c8ffdf0f4cfdf3f7ffd
noncomputable def c2712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2712tll c2712tlr
noncomputable def c2712trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff383ce3f38cce3fcbff2f03bcce
noncomputable def c2712trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f0c0cc3ff0fcf3f
noncomputable def c2712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c2712trl c2712trr
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2712t⟩
theorem c2712tll_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tll.values = true := by
  decide +kernel
theorem c2712tlr_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tlr.values = true := by
  decide +kernel
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2712tll c2712tlr (by decide +kernel) c2712tll_closed c2712tlr_closed
theorem c2712trl_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712trl.values = true := by
  decide +kernel
theorem c2712trr_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712trr.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c2712trl c2712trr (by decide +kernel) c2712trl_closed c2712trr_closed
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 17374839217
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc330fc8ccef33bc3f
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 16677239237
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4cfd03c70f133c4cccf33300c00c3030f033c31
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3f0ffb3fe3ffbff233fb3f2f0c83f23fcbcfe
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 16677239277
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb0f133f7cfd30c7c3100c0c0cf0300f1
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc3f8cfef3fbff20fcb3f23fc80fe
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 16677239337
noncomputable def c2716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3ff0c83f233fbc3103c4c0c00c000cf030cfd
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2716t⟩
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  decide +kernel
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 16677239377
noncomputable def c2717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0f83f230f8cfef3f40f133f7c0c00c3c30f0c7c32
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2717t⟩
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  decide +kernel
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 16677239397
noncomputable def c2718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc3f233fbcfe03c4cfd00c3c0cf0c7c32
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2718t⟩
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  decide +kernel
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 16677239437
noncomputable def c2719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3ff0c83f233f80f133f7c3c00c3c30f0c7cfd
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2719t⟩
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  decide +kernel
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 16677239457
noncomputable def c2720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbcfe03c4cfd00c3c3cf0c7c32
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2720t⟩
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  decide +kernel
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 16677239477
noncomputable def c2721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbcfe03c4cfd00c3c3cf0c7c32
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2721t⟩
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  decide +kernel
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 16677239537
noncomputable def c2722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f03f000c3c30f0f03fc
noncomputable def c2722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffcfefffbc3f0fcbc3ef3f4ffdf0c8cfe
noncomputable def c2722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2722tl c2722tr
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2722t⟩
theorem c2722tl_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tl.values = true := by
  decide +kernel
theorem c2722tr_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tr.values = true := by
  decide +kernel
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2722tl c2722tr (by decide +kernel) c2722tl_closed c2722tr_closed
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 16677239557
noncomputable def c2723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ffc320fc8cfe03c4cfd00c3c3cf0c7cfd
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2723t⟩
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  decide +kernel
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 16677239577
noncomputable def c2724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233fbcfe03c4cfd00c3c3cf0c7c32
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2724t⟩
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  decide +kernel
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 16677239597
noncomputable def c2725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff33f83f2f0fbcfef3f40f133f7c3c00c3c30f0c7c32
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2725t⟩
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  decide +kernel
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 16744439217
noncomputable def c2726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf3c7c3d33f40f100c3030f0c4cf1
noncomputable def c2726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffef00c3fe0fc8cfef3f8ffe
noncomputable def c2726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2726tl c2726tr
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2726t⟩
theorem c2726tl_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tl.values = true := by
  decide +kernel
theorem c2726tr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tr.values = true := by
  decide +kernel
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2726tl c2726tr (by decide +kernel) c2726tl_closed c2726tr_closed
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 17384439217
noncomputable def c2727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccfef0c83f2f3fbc3d33f7c3100c3c3003c7cfd
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2727t⟩
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  decide +kernel
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 16683639217
noncomputable def c2728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3e33fbcfe33f7c3200c3c3103c43f2
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2728t⟩
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  decide +kernel
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 16686839217
noncomputable def c2729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc8cfef3f8cfd00c3c3103c7c32
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2729t⟩
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  decide +kernel
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 16693239237
noncomputable def c2730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4fccff33c31c3303cc00c000c03333cc
noncomputable def c2730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffff233fbcfe0fcb3f233f7cfdf0c8ff2
noncomputable def c2730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2730tl c2730tr
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2730t⟩
theorem c2730tl_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tl.values = true := by
  decide +kernel
theorem c2730tr_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730tr.values = true := by
  decide +kernel
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2730tl c2730tr (by decide +kernel) c2730tl_closed c2730tr_closed
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 16693239257
noncomputable def c2731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fd3f33fcc00c03cccf33c31
noncomputable def c2731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef3f8c3fcfc8ff2f3f7c320fcbff2
noncomputable def c2731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2731tl c2731tr
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2731t⟩
theorem c2731tl_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731tl.values = true := by
  decide +kernel
theorem c2731tr_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731tr.values = true := by
  decide +kernel
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2731tl c2731tr (by decide +kernel) c2731tl_closed c2731tr_closed
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 16693239277
noncomputable def c2732tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333ff033303f000c0cf0f3c0ff0
noncomputable def c2732tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff40f13f33fccf0c43f1
noncomputable def c2732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2732tll c2732tlr
noncomputable def c2732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3fffc3fcffbffe33ffcfec3f8cfef0fbc320fcb03e03f83fe
noncomputable def c2732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2732tl c2732tr
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2732t⟩
theorem c2732tll_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tll.values = true := by
  decide +kernel
theorem c2732tlr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tlr.values = true := by
  decide +kernel
theorem c2732tl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2732tll c2732tlr (by decide +kernel) c2732tll_closed c2732tlr_closed
theorem c2732tr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tr.values = true := by
  decide +kernel
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2732tl c2732tr (by decide +kernel) c2732tl_closed c2732tr_closed
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 16693239297
noncomputable def c2733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0c40f1c3c73cc3f330cc00c00cc0f33fcc
noncomputable def c2733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff3f803ff0ffff230fb3f2f0c83f23fc8cfe
noncomputable def c2733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2733tl c2733tr
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2733t⟩
theorem c2733tl_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tl.values = true := by
  decide +kernel
theorem c2733tr_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tr.values = true := by
  decide +kernel
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2733tl c2733tr (by decide +kernel) c2733tl_closed c2733tr_closed
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 16693239337
noncomputable def c2734tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4243281000e000de54003aeb683c7a4e0000a04000000328101de02d6c90077d975b24000000006000005a1218000015b4247000396b683c
noncomputable def c2734tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1df684923cef4d6cbab63bd35b41b28077800048f00000194e0800048653827a5a5ad9705e96aeb65c13bd20000e08ef48005a9e
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1009006485) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xbad8b5b5975016b684ab6856cb000b090c0018000), (unpackWindows 4 3 5 0x1de77a40038000), c2734t⟩
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734tl.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734tr.values = true := by
  decide +kernel
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1009006485) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 16693239377
noncomputable def c2735tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xeb98da54003cecf5c10000000ca040002e63281000e000da5407680b3b2401daf5d6c900004ecf81c000000006000003d7318000015b3e071a938000281
noncomputable def c2735tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x76800048f01daf5cd23c00396767b6000ebad9ed8ed4d9ebace000167c0e08ed4800599e3b520000e08000006538200013194e0800059eb99e
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1030550977) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5d6c59d9ebabd7301675b3e767d9eb000ab98c0018000), (unpackWindows 4 3 5 0x1da76a40038000), c2735t⟩
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tl.values = true := by
  decide +kernel
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tr.values = true := by
  decide +kernel
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1030550977) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 16693239397
noncomputable def c2736tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03200fc830fd3c3f7f0fdfcf33f031000c033cc3cf3000f1
noncomputable def c2736tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc0f3f0fcfcff3ffc3f8f03f3cfcbf3f23c3fbf03f
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2736t⟩
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tl.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tr.values = true := by
  decide +kernel
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 16693239437
noncomputable def c2737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c2737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccfef3fbc3203c4cfdf3f43f2
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2737t⟩
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tl.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tr.values = true := by
  decide +kernel
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 16693239457
noncomputable def c2738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0fc3f2f3f7c3233fbc3103c4ffc00c03fcfff0cfd
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2738t⟩
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  decide +kernel
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 16693239477
noncomputable def c2739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3ff0c83f233fbc3103c4ffc00c03fcfff0cfd
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2739t⟩
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  decide +kernel
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 16693239497
noncomputable def c2740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffcf0c43fc00c0cfcf3f0ffc
noncomputable def c2740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fccfef0c83f2f0fbcfe
noncomputable def c2740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2740tl c2740tr
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2740t⟩
theorem c2740tl_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tl.values = true := by
  decide +kernel
theorem c2740tr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tr.values = true := by
  decide +kernel
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2740tl c2740tr (by decide +kernel) c2740tl_closed c2740tr_closed
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 16693239537
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff0f8cfe3ff7c320fcbcfe
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 16693239557
noncomputable def c2742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03c43f133f4ffcfff3cfc00c0cfc0ff3c31
noncomputable def c2742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff33fbcfef0c83f2f0fbffe
noncomputable def c2742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2742tl c2742tr
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2742t⟩
theorem c2742tl_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tl.values = true := by
  decide +kernel
theorem c2742tr_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742tr.values = true := by
  decide +kernel
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2742tl c2742tr (by decide +kernel) c2742tl_closed c2742tr_closed
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 16693239577
noncomputable def c2743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f133f7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c2743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3f33fbcfef0c83f2f0f83fe
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2743t⟩
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tl.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tr.values = true := by
  decide +kernel
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 16696439217
noncomputable def c2744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33fccfe0fcbc3ef3fbffd0ff4ffd33f4030f0c40f1f3f7c32
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2744t⟩
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  decide +kernel
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 16699639217
noncomputable def c2745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcffef3f83fefffbc3ef0c83f233f4030f0c40f13ff4cfe
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2745t⟩
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  decide +kernel
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 16702839217
noncomputable def c2746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fbc3f0fffc320fc80f100c3c3133f4cfe
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2746t⟩
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  decide +kernel
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 17992439217
noncomputable def c2747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdc3c4cf100c303003c7cf1
noncomputable def c2747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fffcef00cc3f0f3b3cecfc8ff2ffc8fce
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2747t⟩
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  decide +kernel
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 17995639217
noncomputable def c2748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x320fcbcf133f7cfd03c70f100c303030c4cf1
noncomputable def c2748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f0ff3ce3f3bfce033b0ce3fcbff200383ce
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2748t⟩
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  decide +kernel
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 17998839217
noncomputable def c2749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cfdf3f43f2c3c4cf100c303003c7cf1
noncomputable def c2749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc3ff0fc0ff3f3bfceffc83cecf3bc03
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2749t⟩
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  decide +kernel
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 18011639217
noncomputable def c2750tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x194e08003d9d39c1000ee9ce704003ce739c1000e000da54ed58003aa100000000601ab400001800000000ca04003d6ce9c1
noncomputable def c2750tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1da000163c0768075b2e000e3ad9cd8ed580004030001674e0780003a7381e0000e9c0e080004e7038200015b3a0780004e7381e
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94176130) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1d6c01d6739ba73b3a75b380018000), (unpackWindows 4 3 5 0x1da76ac0038000), c2750t⟩
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750tl.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750tr.values = true := by
  decide +kernel
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 2) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94176130) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 18024439217
noncomputable def c2751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03f0fcffe0fc83fefffbcf133f40f100c303033c7cfd
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2751t⟩
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  decide +kernel
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 18027639217
noncomputable def c2752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcf133f40f100c3030f0c4cf1
noncomputable def c2752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffffef00c3fef0f8cfef3f8ffe
noncomputable def c2752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2752tl c2752tr
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2752t⟩
theorem c2752tl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tl.values = true := by
  decide +kernel
theorem c2752tr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tr.values = true := by
  decide +kernel
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2752tl c2752tr (by decide +kernel) c2752tl_closed c2752tr_closed
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 18030839217
noncomputable def c2753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00cffefffbc3f0fcbcf133f40f100c303033c43fe
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2753t⟩
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  decide +kernel
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 18040439217
noncomputable def c2754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfd0ff4ffd33c7cf100c303003c43f1
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc030ff8ffefffbc3f
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2754t⟩
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 18043639217
noncomputable def c2755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcfffff83fe3ffbc033ff7cf133f40f100c303033c43f2
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2755t⟩
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  decide +kernel
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 18046839217
noncomputable def c2756tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fefc00c03f20cff8f3fe3c3c7f0f1000c3c030003c430fd
noncomputable def c2756tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cffcf3fffc0fcf0fffc3fff3ff
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2756t⟩
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756tl.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756tr.values = true := by
  decide +kernel
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 18133239217
noncomputable def c2757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fd0f3f400f10c3f4f0fd3ccc3f330000c0f030fc0c33031
noncomputable def c2757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccfff0c33c0fff03ff003bc0ceff3f7c03200fcbf003
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c2757t⟩
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757tl.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757tr.values = true := by
  decide +kernel
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 18165239217
noncomputable def c2758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffd0c3f43ffd3fff73031000c0f3f0fcfc000f1
noncomputable def c2758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffff0ff3cffcf03f00fcbc0fefc00ff03f
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c2758t⟩
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tl.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tr.values = true := by
  decide +kernel
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 18306039297
noncomputable def c2759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3fc00fcfd0fcbc0303f7c0c03c7c3000c0c303030cfd
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2759t⟩
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  decide +kernel
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 18306039337
noncomputable def c2760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33f43f2f00fc0c00c000c30300f1
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2760t⟩
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  decide +kernel
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 18306039357
noncomputable def c2761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f300fc0303cbc3d33f43f200f403103c4c0c00c000cf030c3d
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2761t⟩
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  decide +kernel
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 18306039397
noncomputable def c2762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffc03000cc0300fc0f133f4c0c00c000cf0303f2
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2762t⟩
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  decide +kernel
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 18306039537
noncomputable def c2763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c03f030f00fc
noncomputable def c2763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff00fc3ff3fcffd03c43f133f43f2
noncomputable def c2763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2763tl c2763tr
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2763t⟩
theorem c2763tl_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tl.values = true := by
  decide +kernel
theorem c2763tr_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tr.values = true := by
  decide +kernel
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2763tl c2763tr (by decide +kernel) c2763tl_closed c2763tr_closed
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 18306039557
noncomputable def c2764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffcfd0fcbc0303c40fd00c0c3cf0f0cfd
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2764t⟩
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  decide +kernel
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 18306039597
noncomputable def c2765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff30ffc3f03fccfd0fcbc3c00c0c3c03c7c03
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2765t⟩
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  decide +kernel
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 18626039217
noncomputable def c2766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3f2f0cccfd00c3c3003c7cfd
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2766t⟩
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  decide +kernel
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 18946039237
noncomputable def c2767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f3fc83f2cfcbff233f40f1c3c4ccc00c300cf333cfd
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2767t⟩
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  decide +kernel
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 18946039337
noncomputable def c2768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfccff33f0c3333cccf03030c00c000c3030f0c
noncomputable def c2768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3ff0cff3333f4ffd0fcbcf3
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2768t⟩
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  decide +kernel
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 18946039357
noncomputable def c2769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3d33f433d03c4c3d3cf4fccff33ccc00c0ccc0f30331
noncomputable def c2769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffffcfc3ffcfccf3f3cfc3303c83f2fcccff3
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2769t⟩
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tl.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tr.values = true := by
  decide +kernel
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 18946039397
noncomputable def c2770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff43f203c43f133f43cc3f30ccc00c00f0f333fcc
noncomputable def c2770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0cfcf3ffcfcff3ffcccf30ccff33f3cfc3f
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2770t⟩
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tl.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tr.values = true := by
  decide +kernel
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 18946039537
noncomputable def c2771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fc3f233f4ffdf0cc0f13ff3ffcf3f00300fc0cfc0ff03f1
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2771t⟩
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  decide +kernel
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 18946039557
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33fff43f2f0fccfd0ff7cfc00c0cfc03c4ffd
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 18946039597
noncomputable def c2773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffccfd0fcbcfc00c0cfc03c7c33
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2773t⟩
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  decide +kernel
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 20482039237
noncomputable def c2774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff2f0ff3f2f3f43f23fc80f1c3c4ccc00c300cf330cfd
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2774t⟩
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  decide +kernel
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 20738039257
noncomputable def c2775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ff003300fff2cfc8ff2000fcfdc0f4cfd03c40303333cccc3c43f2
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2775t⟩
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  decide +kernel
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 21698039257
noncomputable def c2776tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x140013fa74046940001ba748c6940001ba7400000026eba6404694001376d08c694001376d0002940001ba7400007001376d004631026eba4c8c631026eba4c00011026eba4c0000000000180000070000ba4c00231026eba4c00294001376d0
noncomputable def c2776tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x4631026ed9bd8c631026ed9bd00011026ed9bd0463400137ead8c63400137ead00231026ed9bd0001400137ead00000026edc9d000f400000ead0000000003281046340013fa748c6340013fa7400007000039950023400137ead
noncomputable def c2776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2422362864244) c2776tll c2776tlr
noncomputable def c2776trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x46314ddaf8d28c6314ddaf8d2000114ddaf8d20000000065382000004ddaf8d2002314ddaf8d20469400009efd8d29400000eed0029400009efd8c634026ed7d100234026ed7d104634026ed7d10529400000eed8c69400009efd
noncomputable def c2776trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x529400009bf78d29400009bf78c69d00009fdf0029d00009fdf0469d00009fdf000f400009bf78c633001375b700233001375b704633001375b70529d00000da7a529d00000483000f30000058f8d29d00000da700019001375b7
noncomputable def c2776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 33659658699907) c2776trl c2776trr
noncomputable def c2776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 85940164561) c2776tl c2776tr
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 4 5 0x137026ed000090000300000), (unpackWindows 16 4 5 0x8d294052948c69404694002948c6340463400234000f4000148c6310463100231000110000700000), c2776t⟩
theorem c2776tll_closed : every (GhostNGram.checkLocal c2776M c2776S 3) c2776tll.values = true := by
  decide +kernel
theorem c2776tlr_closed : every (GhostNGram.checkLocal c2776M c2776S 3) c2776tlr.values = true := by
  decide +kernel
theorem c2776tl_closed : every (GhostNGram.checkLocal c2776M c2776S 3) c2776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2422362864244) c2776tll c2776tlr (by decide +kernel) c2776tll_closed c2776tlr_closed
theorem c2776trl_closed : every (GhostNGram.checkLocal c2776M c2776S 3) c2776trl.values = true := by
  decide +kernel
theorem c2776trr_closed : every (GhostNGram.checkLocal c2776M c2776S 3) c2776trr.values = true := by
  decide +kernel
theorem c2776tr_closed : every (GhostNGram.checkLocal c2776M c2776S 3) c2776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 33659658699907) c2776trl c2776trr (by decide +kernel) c2776trl_closed c2776trr_closed
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 3) c2776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 85940164561) c2776tl c2776tr (by decide +kernel) c2776tl_closed c2776tr_closed
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 20485239277
noncomputable def c2777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300ef0fcff20fcb3f2ffcb0f133f7ccc00c0ccc03c7cfd
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2777t⟩
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  decide +kernel
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 20491639277
noncomputable def c2778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4cfdf3f4c3100c0cccf3300f1
noncomputable def c2778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc0cec33800ecfc8ff2ffcb00e
noncomputable def c2778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2778tl c2778tr
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2778t⟩
theorem c2778tl_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778tl.values = true := by
  decide +kernel
theorem c2778tr_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778tr.values = true := by
  decide +kernel
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2778tl c2778tr (by decide +kernel) c2778tl_closed c2778tr_closed
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 20501239277
noncomputable def c2779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f0fc800ec0380f103f40cc00c0c303330cfd
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2779t⟩
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  decide +kernel
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 20507639277
noncomputable def c2780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c8ffd00cbff1f3c4ff133f40f13cc7f3130c40303330fccf0c4cf1
noncomputable def c2780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff3f383cecf3bc3fc33b30e033b00e3cc83f20c38cce
noncomputable def c2780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2780tl c2780tr
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2780t⟩
theorem c2780tl_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tl.values = true := by
  decide +kernel
theorem c2780tr_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780tr.values = true := by
  decide +kernel
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2780tl c2780tr (by decide +kernel) c2780tl_closed c2780tr_closed
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 20517239277
noncomputable def c2781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdc330ccc00c0c300333ccc
noncomputable def c2781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00fb03e30fcff2f3f43f2cfcbff2
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2781t⟩
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tl.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781tr.values = true := by
  decide +kernel
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 1) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 20523639277
noncomputable def c2782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7c3100c0cccf3300f1
noncomputable def c2782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0f8cfef3fbff20fcb3f23fcb03e
noncomputable def c2782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2782tl c2782tr
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2782t⟩
theorem c2782tl_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tl.values = true := by
  decide +kernel
theorem c2782tr_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782tr.values = true := by
  decide +kernel
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2782tl c2782tr (by decide +kernel) c2782tl_closed c2782tr_closed
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 20533239277
noncomputable def c2783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff4fcc03c43f13fc0ccc00c0cf00fc03cc
noncomputable def c2783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcffc3f83fe0fcb03e03fb3fe
noncomputable def c2783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2783tl c2783tr
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2783t⟩
theorem c2783tl_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tl.values = true := by
  decide +kernel
theorem c2783tr_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783tr.values = true := by
  decide +kernel
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2783tl c2783tr (by decide +kernel) c2783tl_closed c2783tr_closed
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 20536439277
noncomputable def c2784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f13fc40f100c0ccc3f30cf1
noncomputable def c2784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3fe0fcb03ec3fb3fe
noncomputable def c2784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2784tl c2784tr
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2784t⟩
theorem c2784tl_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tl.values = true := by
  decide +kernel
theorem c2784tr_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784tr.values = true := by
  decide +kernel
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2784tl c2784tr (by decide +kernel) c2784tl_closed c2784tr_closed
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 20482039297
noncomputable def c2785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff4fcc03c43f13fc0ccc00c0cf00fc03cc
noncomputable def c2785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ff0fcb03ff0fccff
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
noncomputable def c2786M : Machine 4 := unpackMachine4 20482039337
noncomputable def c2786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc3f2f0fc0f100c030c3330cfd
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2786t⟩
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  decide +kernel
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 20610039357
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3df0f433dccf40f1c3c7ccc00c0cccc0c703d
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc3f300fc03330f3f23fcbcf2f3f4cf20fcbff2
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 20738039357
noncomputable def c2788tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc3ffc030cc00f30f3f0000c030f00cfc03ff0
noncomputable def c2788tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffd0c3f403fd03ff40f3d03cc400f100cf43f3d
noncomputable def c2788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2788tll c2788tlr
noncomputable def c2788trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff3ff0cc03f3c0fcf3c300fc830c30cf0c3fc3
noncomputable def c2788trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffff33fffcfff0fffc33ff0c3fcc3fff0ffcf3ff
noncomputable def c2788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c2788trl c2788trr
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0xf0c0), c2788t⟩
theorem c2788tll_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tll.values = true := by
  decide +kernel
theorem c2788tlr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tlr.values = true := by
  decide +kernel
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2788tll c2788tlr (by decide +kernel) c2788tll_closed c2788tlr_closed
theorem c2788trl_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788trl.values = true := by
  decide +kernel
theorem c2788trr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788trr.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c2788trl c2788trr (by decide +kernel) c2788trl_closed c2788trr_closed
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 20866039357
noncomputable def c2789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0cf403103c403d0c30f0c00c000c3030ccc
noncomputable def c2789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ffcfff03330fcc3300fc0333f40f20fc8f03
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2789t⟩
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tl.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tr.values = true := by
  decide +kernel
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 20930039357
noncomputable def c2790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3f2330c33d00c0ccc03c4cfd
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2790t⟩
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  decide +kernel
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 21058039357
noncomputable def c2791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f10cf4fcc00c00f033300f1
noncomputable def c2791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f0fc8cc33f0c33f
noncomputable def c2791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2791tl c2791tr
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2791t⟩
theorem c2791tl_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tl.values = true := by
  decide +kernel
theorem c2791tr_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791tr.values = true := by
  decide +kernel
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2791tl c2791tr (by decide +kernel) c2791tl_closed c2791tr_closed
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 21186039357
noncomputable def c2792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d03c4c3df0f4ccc00c3c30f033ccc
noncomputable def c2792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf3f3cc3f2fcf4cfdf3f7c33
noncomputable def c2792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2792tl c2792tr
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2792t⟩
theorem c2792tl_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tl.values = true := by
  decide +kernel
theorem c2792tr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tr.values = true := by
  decide +kernel
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2792tl c2792tr (by decide +kernel) c2792tl_closed c2792tr_closed
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 21378039357
noncomputable def c2793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3f233cc33d00c0ccc03c4cfd
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2793t⟩
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  decide +kernel
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 21506039357
noncomputable def c2794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff4c3d0cf4f3d3f3033100c0ccc0f300f1
noncomputable def c2794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffff3f0fff3f33cfcf30fcbc33fcccff3
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2794t⟩
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tl.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794tr.values = true := by
  decide +kernel
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 1) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 21570039357
noncomputable def c2795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffd03c8cfd0cf4f3d0ff433103c43cc00c0ccc3f30c3d
noncomputable def c2795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcff3ffcccf3f0cff33f3cfc3f
noncomputable def c2795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2795tl c2795tr
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2795t⟩
theorem c2795tl_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795tl.values = true := by
  decide +kernel
theorem c2795tr_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795tr.values = true := by
  decide +kernel
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2795tl c2795tr (by decide +kernel) c2795tl_closed c2795tr_closed
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 21698039357
noncomputable def c2796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffcff30fc8cf3f0fccfd0fc433d3f300300fc0ccc03c4ffd
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2796t⟩
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  decide +kernel
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 20485239377
noncomputable def c2797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0c38ffd0fcbc3f0fc4fcc03c43f000c00f03330cfd
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2797t⟩
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  decide +kernel
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 20488439377
noncomputable def c2798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc830e03c40303330cfd
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2798t⟩
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  decide +kernel
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 20501239377
noncomputable def c2799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc30ef0fccfd00c0ccc03c43f2
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2799t⟩
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 1) c2799t.values = true := by
  decide +kernel
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 20507639377
noncomputable def c2800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cf13fc4cfd30c4f3100c0ccc3f300f1
noncomputable def c2800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fc0ce0cc83f20c383ce
noncomputable def c2800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2800tl c2800tr
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2800t⟩
theorem c2800tl_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tl.values = true := by
  decide +kernel
theorem c2800tr_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tr.values = true := by
  decide +kernel
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2800tl c2800tr (by decide +kernel) c2800tl_closed c2800tr_closed
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 20517239377
noncomputable def c2801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f133c4ff133303cc00c0cf03fc0fcc
noncomputable def c2801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cf83fe3ff43320fcbc3f
noncomputable def c2801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2801tl c2801tr
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2801t⟩
theorem c2801tl_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tl.values = true := by
  decide +kernel
theorem c2801tr_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801tr.values = true := by
  decide +kernel
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2801tl c2801tr (by decide +kernel) c2801tl_closed c2801tr_closed
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 20520439377
noncomputable def c2802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0fc833e0ff8cf100c0ccc03c4cfd
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2802t⟩
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  decide +kernel
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 20533239377
noncomputable def c2803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fc3f20cfbf3f33f40f10fc4ccc00c00f03f30ffd
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2803t⟩
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  decide +kernel
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 20536439377
noncomputable def c2804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33ef0fccfd00c0ccc03c43f2
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2804t⟩
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  decide +kernel
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 20482039397
noncomputable def c2805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0cfc3f2f0fff3f33f40f10fc4ccc00c00f03f30ffd
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2805t⟩
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  decide +kernel
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 20482039437
noncomputable def c2806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfdf3f43f233f3cfc00c3c30f0f00f1
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2806t⟩
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  decide +kernel
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 20738039457
noncomputable def c2807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ff003f00fff2cfc8ff2000fcfdf0f4cfd03c403033f3cfcc3c43f2
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2807t⟩
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  decide +kernel
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 21058039457
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33f43f2f00c0f130f4cfc00c00fcf3f3c3d
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 21186039457
noncomputable def c2809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fccfdf3f43f2f3f00f100c3c3033f3c3d
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2809t⟩
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  decide +kernel
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 21698039457
noncomputable def c2810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff0fc8cfdf3f7c3303c4ffcfff3cfc00c0cfc0ff3c3d
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2810t⟩
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  decide +kernel
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 20485239477
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf133f40f1c3c4cf1c3f0cfc00c303003f3cfc
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcef0fc3cecf38fceffc8c0e0fcb3f23fcbc0e
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 20491639477
noncomputable def c2812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4cfdf3f4c3100c0cfcf3f00f1
noncomputable def c2812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0380cec33bff20fcb3f23fc800e
noncomputable def c2812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2812tl c2812tr
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2812t⟩
theorem c2812tl_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tl.values = true := by
  decide +kernel
theorem c2812tr_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812tr.values = true := by
  decide +kernel
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2812tl c2812tr (by decide +kernel) c2812tl_closed c2812tr_closed
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 20507639477
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3320fc8ffd3fc4cfd00c8f3103c4ffc00c0cfc30c4cf1
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffffff3bc3ffcfc0cef338f0e303bc0efc383ce
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 1) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 20510839477
noncomputable def c2814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230383f133f4ffd33f0ffc00c00f003f00f1
noncomputable def c2814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffc3f3cfff3fff3803f3c3bf0ef338c3f
noncomputable def c2814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2814tl c2814tr
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2814t⟩
theorem c2814tl_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814tl.values = true := by
  decide +kernel
theorem c2814tr_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814tr.values = true := by
  decide +kernel
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2814tl c2814tr (by decide +kernel) c2814tl_closed c2814tr_closed
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 20517239477
noncomputable def c2815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfd0fcbc3ef3f00f100c3c3033f0cfd
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2815t⟩
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 1) c2815t.values = true := by
  decide +kernel
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 20523639477
noncomputable def c2816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3f0fcbc3e33f80f133f7cfc00c0cfcf0c7c32
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2816t⟩
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 1) c2816t.values = true := by
  decide +kernel
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 20533239477
noncomputable def c2817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fcbc3e03c403033f0cfd
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2817t⟩
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  decide +kernel
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 20536439477
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fcbc3e03c403033f0cfd
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 20539639477
noncomputable def c2819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fcffef3f83fefffbc3e3ff43f203c403033f0ffc33f4cfe
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2819t⟩
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  decide +kernel
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 20542839477
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83f133f4ffd0ff0ffc00c03f033f00f1
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffffbc3f33fbcfe3ff8cff
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 20482039497
noncomputable def c2821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xfcbc3f03c403033f0cfd
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2821t⟩
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  decide +kernel
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 20482039537
noncomputable def c2822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3f233f4ffdf0fcffc03c4cfc00c03f00ff03f1
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2822t⟩
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  decide +kernel
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 20482039557
noncomputable def c2823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffff0fcffd0fc8cff33f40f10fc43fc00c0cfc3ff03fd
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2823t⟩
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  decide +kernel
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 20485239577
noncomputable def c2824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc3f20f380f100c00fc33f0cfd
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2824t⟩
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  decide +kernel
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 20488439577
noncomputable def c2825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f20f38c3f03c40fd00c00fc33f0cfd
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2825t⟩
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  decide +kernel
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 20491639577
noncomputable def c2826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cef0fc3f200380ce03c4cfd00c0cfc30c4032
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2826t⟩
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 1) c2826t.values = true := by
  decide +kernel
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 20494839577
noncomputable def c2827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0fc3f20f380ff33f40f10fc4cfc00c03f03ff0ffd
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2827t⟩
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 1) c2827t.values = true := by
  decide +kernel
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 20501239577
noncomputable def c2828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3f0fc83cefcfc0f133f4cfc00c03303ff0ffd
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2828t⟩
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 1) c2828t.values = true := by
  decide +kernel
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 20507639577
noncomputable def c2829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff0f383320fcbc3f33f4cf13fc4ffc00c0cfc03c4ffd
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2829t⟩
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  decide +kernel
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 20517239577
noncomputable def c2830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc83fe03c403033f0cfd
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2830t⟩
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 1) c2830t.values = true := by
  decide +kernel
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 20520439577
noncomputable def c2831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc83fe03c403033f0cfd
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2831t⟩
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  decide +kernel
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 20523639577
noncomputable def c2832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3ffbffef3fbc3e33f83fef0c80f133f7cfc00c0cfcf0c43f2
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2832t⟩
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  decide +kernel
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 20526839577
noncomputable def c2833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fc3fef0ffcff3ff40f133f43fc00c0cfc3ff03f2
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2833t⟩
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  decide +kernel
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 20533239577
noncomputable def c2834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3fe3ff43f2f0fc0f10fc4cfc00c03f03ff0cfd
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2834t⟩
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  decide +kernel
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 20536439577
noncomputable def c2835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0fc83fef0fc3f133f4ffc00c0cfc03c4ffd
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2835t⟩
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  decide +kernel
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 20539639577
noncomputable def c2836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3f20ffbc3f03c4cfd00c0cfc3ff0ffd
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2836t⟩
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  decide +kernel
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 20482039597
noncomputable def c2837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffffffc3f3ff43f2f3fc0f10fc4cfc00c03f03ff0cfd
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2837t⟩
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  decide +kernel
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 21762039217
noncomputable def c2838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3f2f0fc03003c4cfd
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2838t⟩
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  decide +kernel
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 23045239237
noncomputable def c2839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccef0ffff2cfc8ff23338cfdf3f40f100c300cc3c43f2
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2839t⟩
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  decide +kernel
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 23045239277
noncomputable def c2840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4cfdf3f4c3100c000cc0300f1
noncomputable def c2840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef3380cecfc8ff2ffcb0ce
noncomputable def c2840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2840tl c2840tr
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2840t⟩
theorem c2840tl_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tl.values = true := by
  decide +kernel
theorem c2840tr_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840tr.values = true := by
  decide +kernel
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2840tl c2840tr (by decide +kernel) c2840tl_closed c2840tr_closed
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 23045239337
noncomputable def c2841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f0fc80ce33380f103f400c00c0c30c030cfd
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2841t⟩
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  decide +kernel
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 23045239377
noncomputable def c2842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30c83f233380f100c300cf0c4cfd
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2842t⟩
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  decide +kernel
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 23045239437
noncomputable def c2843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdc0f00f100c0c3000f30f1
noncomputable def c2843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f333bcce30fc0cecfc8ff2ffcb0ce
noncomputable def c2843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2843tl c2843tr
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2843t⟩
theorem c2843tl_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tl.values = true := by
  decide +kernel
theorem c2843tr_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843tr.values = true := by
  decide +kernel
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 1) c2843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2843tl c2843tr (by decide +kernel) c2843tl_closed c2843tr_closed
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 23045239457
noncomputable def c2844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f4c3100c003cc0f00f1
noncomputable def c2844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef3380cecfc8ff2ffcb0ce
noncomputable def c2844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2844tl c2844tr
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2844t⟩
theorem c2844tl_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tl.values = true := by
  decide +kernel
theorem c2844tr_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844tr.values = true := by
  decide +kernel
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 1) c2844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2844tl c2844tr (by decide +kernel) c2844tl_closed c2844tr_closed
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 23045239477
noncomputable def c2845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f333bcce3fc83f2cfcbff2f3f70f133f7c3100c303c03c4c32
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2845t⟩
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 1) c2845t.values = true := by
  decide +kernel
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 23045239537
noncomputable def c2846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc70fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c2846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff33383ce0ff4ffd0fc8fce
noncomputable def c2846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2846tl c2846tr
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2846t⟩
theorem c2846tl_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tl.values = true := by
  decide +kernel
theorem c2846tr_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846tr.values = true := by
  decide +kernel
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 1) c2846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2846tl c2846tr (by decide +kernel) c2846tl_closed c2846tr_closed
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 23045239557
noncomputable def c2847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1cff00f133c70fc00c303c03f03fc
noncomputable def c2847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3f3bc3ff3fccce33f4ffd0fc83ce
noncomputable def c2847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2847tl c2847tr
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2847t⟩
theorem c2847tl_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tl.values = true := by
  decide +kernel
theorem c2847tr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tr.values = true := by
  decide +kernel
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2847tl c2847tr (by decide +kernel) c2847tl_closed c2847tr_closed
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 23112439217
noncomputable def c2848tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0fcb0fdc0f40fd33f4cf1f3c40f100c3030c3c403d
noncomputable def c2848tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fffcecf38fce300cccef3380ce3fcbff2c3383ce
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2848t⟩
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tl.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848tr.values = true := by
  decide +kernel
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 1) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 23752439217
noncomputable def c2849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff338c33ffcb3f23fc8ccef3f703d33f40f100c3c30c3c43f2
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2849t⟩
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 1) c2849t.values = true := by
  decide +kernel
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 23051639217
noncomputable def c2850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2f3f40320fcb0f100c0c3103c4cfd
noncomputable def c2850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcccef3380ceffc800ec03b0ce
noncomputable def c2850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2850tl c2850tr
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2850t⟩
theorem c2850tl_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tl.values = true := by
  decide +kernel
theorem c2850tr_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850tr.values = true := by
  decide +kernel
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 1) c2850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2850tl c2850tr (by decide +kernel) c2850tl_closed c2850tr_closed
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 23118839217
noncomputable def c2851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fc8cfdf3f4cf233c7cf100c303003c7c3d
noncomputable def c2851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3ffc03c0ffc3f0f38fceffc8ccef33bfce
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2851t⟩
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tl.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tr.values = true := by
  decide +kernel
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 23758839217
noncomputable def c2852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ffc3ff3383f2333bc3333c8cfdf3f40f100c3c30f0f7cf2
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2852t⟩
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  decide +kernel
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 23061239237
noncomputable def c2853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3f383f2333bc3f33f40f10fc43f000c00f00c30ffd
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2853t⟩
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853t.values = true := by
  decide +kernel
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 23061239257
noncomputable def c2854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8cce03c40300c30cfd
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2854t⟩
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 1) c2854t.values = true := by
  decide +kernel
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 23061239337
noncomputable def c2855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcccef0fccfd00c030c03c43f2
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2855t⟩
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  decide +kernel
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 23061239377
noncomputable def c2856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ffcfc0ce00c83f23338f3103c430c00c033030c4cfd
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2856t⟩
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  decide +kernel
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 23061239437
noncomputable def c2857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c4cfd0ff4ff000c033033c033c
noncomputable def c2857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc3f33383ce3f3bf3f
noncomputable def c2857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2857tl c2857tr
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2857t⟩
theorem c2857tl_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tl.values = true := by
  decide +kernel
theorem c2857tr_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tr.values = true := by
  decide +kernel
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2857tl c2857tr (by decide +kernel) c2857tl_closed c2857tr_closed
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 23061239457
noncomputable def c2858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fcfce33383cef0fcffd3fc4cfd03c40300cc033c33c43f2
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2858t⟩
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  decide +kernel
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 23061239537
noncomputable def c2859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0fccce3f3bf3f3ff43f133f433c00c00f003c43f2
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2859t⟩
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  decide +kernel
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 23061239557
noncomputable def c2860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcccef0fccfd00c033c03c43f2
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2860t⟩
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  decide +kernel
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 23067639217
noncomputable def c2861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8cfd3ff403203c4cf100c0c313cc4ff1
noncomputable def c2861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0fff3ff3fc3ce0c380ce3338fce
noncomputable def c2861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2861tl c2861tr
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2861t⟩
theorem c2861tl_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tl.values = true := by
  decide +kernel
theorem c2861tr_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tr.values = true := by
  decide +kernel
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2861tl c2861tr (by decide +kernel) c2861tl_closed c2861tr_closed
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
