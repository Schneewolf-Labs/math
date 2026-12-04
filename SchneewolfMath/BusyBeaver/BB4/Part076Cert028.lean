import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c2801M : Machine 4 := unpackMachine4 18750567487
noncomputable def c2801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3fff3f80f233f80310000c3cf0c7c33
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2801t⟩
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  decide +kernel
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 21310567487
noncomputable def c2802t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff003c8f0fe3c0cc003100000303c03ff3f031
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2802t⟩
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 2) c2802t.values = true := by
  decide +kernel
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 852975487
noncomputable def c2803tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf303f00c3003000003000f003300
noncomputable def c2803tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c7f3cf0f033c3cf0031
noncomputable def c2803tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c2803tll c2803tlr
noncomputable def c2803trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3203cbf0d3037c0d3c37c32
noncomputable def c2803trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cfccefc380ce333bc33
noncomputable def c2803tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2803trl c2803trr
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2803t⟩
theorem c2803tll_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tll.values = true := by
  decide +kernel
theorem c2803tlr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tlr.values = true := by
  decide +kernel
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c2803tll c2803tlr (by decide +kernel) c2803tll_closed c2803tlr_closed
theorem c2803trl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803trl.values = true := by
  decide +kernel
theorem c2803trr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803trr.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2803trl c2803trr (by decide +kernel) c2803trl_closed c2803trr_closed
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 856175487
noncomputable def c2804tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3000c0c3033000003000f003f00
noncomputable def c2804tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc7c310cc4031f0f0f3cfcf0c31
noncomputable def c2804tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c2804tll c2804tlr
noncomputable def c2804trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc32fcc8f0d3037c0d0c37f0d
noncomputable def c2804trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fcccccef03bf0e033bcce
noncomputable def c2804tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2804trl c2804trr
noncomputable def c2804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2804tl c2804tr
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2804t⟩
theorem c2804tll_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tll.values = true := by
  decide +kernel
theorem c2804tlr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tlr.values = true := by
  decide +kernel
theorem c2804tl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c2804tll c2804tlr (by decide +kernel) c2804tll_closed c2804tlr_closed
theorem c2804trl_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804trl.values = true := by
  decide +kernel
theorem c2804trr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804trr.values = true := by
  decide +kernel
theorem c2804tr_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2804trl c2804trr (by decide +kernel) c2804trl_closed c2804trr_closed
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2804tl c2804tr (by decide +kernel) c2804tl_closed c2804tr_closed
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 859375487
noncomputable def c2805tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c03300f00fc000c0f00030000030003003300
noncomputable def c2805tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f310037c310cc4f31fcf003130f3c3c3cf0c31
noncomputable def c2805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15552) c2805tll c2805tlr
noncomputable def c2805trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20038332fcc80f2fc34032f03430d3c37c32
noncomputable def c2805trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfccef0cff33fc380cef03830e3c38cce
noncomputable def c2805tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2805trl c2805trr
noncomputable def c2805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2805tl c2805tr
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2805t⟩
theorem c2805tll_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tll.values = true := by
  decide +kernel
theorem c2805tlr_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tlr.values = true := by
  decide +kernel
theorem c2805tl_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15552) c2805tll c2805tlr (by decide +kernel) c2805tll_closed c2805tlr_closed
theorem c2805trl_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805trl.values = true := by
  decide +kernel
theorem c2805trr_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805trr.values = true := by
  decide +kernel
theorem c2805tr_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2805trl c2805trr (by decide +kernel) c2805trl_closed c2805trr_closed
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2805tl c2805tr (by decide +kernel) c2805tl_closed c2805tr_closed
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 833815487
noncomputable def c2806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33f037c3203cbc3c00c403c0003c0030f0c0d
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2806t⟩
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  decide +kernel
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 833823487
noncomputable def c2807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc0df0c80f200c400d0003c0030f0c0d
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2807t⟩
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  decide +kernel
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 853031487
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f038c33003bc3203c8c0e3037c3c00c403c0003c0030f3c0d
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 856231487
noncomputable def c2809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33303bc0e03c8032f0c800e30340310037c000000c0030f3c0d
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2809t⟩
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  decide +kernel
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 8513839487
noncomputable def c2810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f30cfc3203cbc333037c3c00c403c0003c0030f3c0d
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2810t⟩
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  decide +kernel
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 9793839487
noncomputable def c2811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cfc3203cbc33f03400d3034c3c0003c0000c4c32
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2811t⟩
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  decide +kernel
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 21313839487
noncomputable def c2812t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0fc303f3c0fc00f2fc037f0323c0cc00313c3f3f0fc003f00000fc000303c0c3f0f00d
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c2812t⟩
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812t.values = true := by
  decide +kernel
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 22593839487
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe274d4d40004d5128100015544a04ed4800271d000f3545a50003d55169400000000401a938000100000e0009a500000002281
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1daaaaab1c0002aaa89f01da013a69c076ba6aac70000a894e08076800048b000f55554d4ed4800038200000114e080003a6a89f
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020613941) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2aaacd5513a755466a8804e5554e9a80010000), (unpackWindows 4 3 5 0x1da76a40038000), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 2) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 2) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 2) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020613941) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 853063487
noncomputable def c2814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c313cf3f3c00c7c3c0003c0030f033c
noncomputable def c2814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f33bc3333cfc0ef0f7c3203c8cce
noncomputable def c2814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2814tl c2814tr
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2814t⟩
theorem c2814tl_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814tl.values = true := by
  decide +kernel
theorem c2814tr_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814tr.values = true := by
  decide +kernel
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 1) c2814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2814tl c2814tr (by decide +kernel) c2814tl_closed c2814tr_closed
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 856263487
noncomputable def c2815tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f1fc0c40f313c3c43f3c00003f0000c0f00031
noncomputable def c2815tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33d3c0f7f03d0ccf4fff13cfc7f3f10ffc7fff1
noncomputable def c2815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c2815tll c2815tlr
noncomputable def c2815trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce003c80cf23c33bff3d03cf43f3d3fcf7f032
noncomputable def c2815trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff3fff38f0333cfcc3fce3cf3bf3ce03f38ffce
noncomputable def c2815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c2815trl c2815trr
noncomputable def c2815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c2815tl c2815tr
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2815t⟩
theorem c2815tll_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tll.values = true := by
  decide +kernel
theorem c2815tlr_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tlr.values = true := by
  decide +kernel
theorem c2815tl_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c2815tll c2815tlr (by decide +kernel) c2815tll_closed c2815tlr_closed
theorem c2815trl_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815trl.values = true := by
  decide +kernel
theorem c2815trr_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815trr.values = true := by
  decide +kernel
theorem c2815tr_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c2815trl c2815trr (by decide +kernel) c2815trl_closed c2815trr_closed
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c2815tl c2815tr (by decide +kernel) c2815tl_closed c2815tr_closed
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 888263487
noncomputable def c2816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3df0f40310003c0030f3c31
noncomputable def c2816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc320ff4ffdfff40f2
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
noncomputable def c2817M : Machine 4 := unpackMachine4 3393895487
noncomputable def c2817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303133f3cfc00c7c3c0003c0030f00fc
noncomputable def c2817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303ccf2f0f7c3203cbcf2
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2817t⟩
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tl.values = true := by
  decide +kernel
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817tr.values = true := by
  decide +kernel
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 1) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 4673895487
noncomputable def c2818tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8e68000ae94f158002b9d4cd6000ae75b4480029dc3c72015f54133c8057d5000000008a04003df4f6c401e2015f2b28998057caccd12000040000000001008ace00004026b38000100000e000a251b44df4f6cc
noncomputable def c2818tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x133c8002a5fa25a2bea8fcf1c8002a5fa266000162d2da00574ea01e2000162c0768afaa3f9e68000122800000453828e680001228f15800038201e22be9f968998afa7e54cd60000e08eda00574ea
noncomputable def c2818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2721398664101) c2818tl c2818tr
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x15f4015c0010000), (unpackWindows 15 3 5 0x99e4f1ccf348e6896d0eda513301e344b4076a66b3c56da240038000), c2818t⟩
theorem c2818tl_closed : every (GhostNGram.checkLocal c2818M c2818S 2) c2818tl.values = true := by
  decide +kernel
theorem c2818tr_closed : every (GhostNGram.checkLocal c2818M c2818S 2) c2818tr.values = true := by
  decide +kernel
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 2) c2818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2721398664101) c2818tl c2818tr (by decide +kernel) c2818tl_closed c2818tr_closed
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 5953895487
noncomputable def c2819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130f4cfcf3f0031f0f00fc0003c0030f30fc
noncomputable def c2819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03f033f0ccc0fc3c8cf230cbc3203cbcf2
noncomputable def c2819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2819tl c2819tr
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2819t⟩
theorem c2819tl_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tl.values = true := by
  decide +kernel
theorem c2819tr_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819tr.values = true := by
  decide +kernel
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2819tl c2819tr (by decide +kernel) c2819tl_closed c2819tr_closed
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 8513895487
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f00fc33f0c3c0003c0000f3c3c
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303c0f230f7c3df0c8c33
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 1) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 12353895487
noncomputable def c2821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7cfc00c40fc0003c0030f0cfc
noncomputable def c2821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c03330cbc3203cbc33
noncomputable def c2821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2821tl c2821tr
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2821t⟩
theorem c2821tl_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tl.values = true := by
  decide +kernel
theorem c2821tr_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821tr.values = true := by
  decide +kernel
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2821tl c2821tr (by decide +kernel) c2821tl_closed c2821tr_closed
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 14913895487
noncomputable def c2822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f03cbc3df0cbc3300c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2822t⟩
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  decide +kernel
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 17473895487
noncomputable def c2823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f03cbc3df0cbc3300c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2823t⟩
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  decide +kernel
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 18753895487
noncomputable def c2824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f03cbc3df0cbc3300c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2824t⟩
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  decide +kernel
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 21313895487
noncomputable def c2825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f03cbc3df0cbc3300c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2825t⟩
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 1) c2825t.values = true := by
  decide +kernel
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 5953903487
noncomputable def c2826tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a06edb8a336d46bae28cdb51ceb8a336d4000e0009a50003cd7169400000000401a938000100724e0000400edb8a336d4
noncomputable def c2826tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b9c28ceae40038a335b53b5c28ceae6ed70a33ab901da0146695ae700519a53b52000a275ce4800289d000119ae275ce700519a5
noncomputable def c2826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81203841) c2826tll c2826tlr
noncomputable def c2826trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b9d19d6ee9d76c675bba3b5d19d6eeaed74675bba0000b894e08076c675bba3b520000e09ce4800038200000114e09b76c675bba
noncomputable def c2826trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6b9c0145d3c076c66b7476dda0145d3dd76805174f3b5c28cdcbeed7000274701da000122dae7000048b739c000122dce70002747
noncomputable def c2826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986227821498) c2826trl c2826trr
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1986164636345) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x519cd7100a319ac0010000), (unpackWindows 15 3 5 0xe75daebddb73b6ee739ae75dae3b5cebb5b7680ed739276a40038000), c2826t⟩
theorem c2826tll_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tll.values = true := by
  decide +kernel
theorem c2826tlr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tlr.values = true := by
  decide +kernel
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81203841) c2826tll c2826tlr (by decide +kernel) c2826tll_closed c2826tlr_closed
theorem c2826trl_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826trl.values = true := by
  decide +kernel
theorem c2826trr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826trr.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986227821498) c2826trl c2826trr (by decide +kernel) c2826trl_closed c2826trr_closed
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1986164636345) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 9793903487
noncomputable def c2827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f4f0fdfc3f43f3dfc0f4333d0c3f40ff1000c403f10cff00000fc000303c0fff0f03d
noncomputable def c2827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3f33cf3cf3c0cc00f203fc8f0cfffff43ffd3fff7f3fd0cff4f3fd03ff7f032
noncomputable def c2827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2827tl c2827tr
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2827t⟩
theorem c2827tl_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tl.values = true := by
  decide +kernel
theorem c2827tr_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tr.values = true := by
  decide +kernel
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2827tl c2827tr (by decide +kernel) c2827tl_closed c2827tr_closed
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 12353903487
noncomputable def c2828tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x27a2acb4e0003eab9894027b96cb4e0003e5b5894000000004022b38000100000e000a2500038ab9894
noncomputable def c2828tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe2ae5b140004b55ca501e201572b4f158002a9d00000008a0400065b52810001aae4a04000572da9d
noncomputable def c2828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42658901304) c2828tll c2828tlr
noncomputable def c2828trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1275920c004b64eeda0013593bb6800036a53820013596abd4f15800038200000114e080005725382
noncomputable def c2828trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e32d5659c078d72d95701e2015659c0038ab27470000d93ac7c000564eb1f000f96c9d1c003eab2747
noncomputable def c2828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346473867) c2828trl c2828trr
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1264954101) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x15969b2d6ab915732d572da8055d5642acb2d9564e6c9d5cb40010000), (unpackWindows 5 3 5 0xf13c5600240038000), c2828t⟩
theorem c2828tll_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tll.values = true := by
  decide +kernel
theorem c2828tlr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tlr.values = true := by
  decide +kernel
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42658901304) c2828tll c2828tlr (by decide +kernel) c2828tll_closed c2828tlr_closed
theorem c2828trl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trl.values = true := by
  decide +kernel
theorem c2828trr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828trr.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346473867) c2828trl c2828trr (by decide +kernel) c2828trl_closed c2828trr_closed
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1264954101) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
noncomputable def c2829M : Machine 4 := unpackMachine4 14913903487
noncomputable def c2829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00310fc4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c2829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0fcbc33f0ffffdf0c83fd33f7cfd3ff40f2
noncomputable def c2829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2829tl c2829tr
noncomputable def c2829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2829t⟩
theorem c2829tl_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tl.values = true := by
  decide +kernel
theorem c2829tr_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829tr.values = true := by
  decide +kernel
theorem c2829t_closed : every (GhostNGram.checkLocal c2829M c2829S 1) c2829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2829tl c2829tr (by decide +kernel) c2829tl_closed c2829tr_closed
noncomputable def c2829 : VerifiedNonhalting4 := ⟨c2829M,
  GhostNGram.check_neverHalts c2829M c2829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2829t_closed)⟩
noncomputable def c2830M : Machine 4 := unpackMachine4 16193903487
noncomputable def c2830tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fd00ff430fd3c0f7f03d3c3f43ffc000c4303c00003f0000cff00ff1
noncomputable def c2830tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ff3fffcf033003c80ff23c3fcfffdffff40ffd3cff7f3fd0fff7f032
noncomputable def c2830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2830tl c2830tr
noncomputable def c2830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2830t⟩
theorem c2830tl_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830tl.values = true := by
  decide +kernel
theorem c2830tr_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830tr.values = true := by
  decide +kernel
theorem c2830t_closed : every (GhostNGram.checkLocal c2830M c2830S 2) c2830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2830tl c2830tr (by decide +kernel) c2830tl_closed c2830tr_closed
noncomputable def c2830 : VerifiedNonhalting4 := ⟨c2830M,
  GhostNGram.check_neverHalts c2830M c2830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2830t_closed)⟩
noncomputable def c2831M : Machine 4 := unpackMachine4 18753903487
noncomputable def c2831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f7c3d33f0ffc0003c0030f0031
noncomputable def c2831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff0c80f20ff4ffdfff43f2
noncomputable def c2831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2831tl c2831tr
noncomputable def c2831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2831t⟩
theorem c2831tl_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tl.values = true := by
  decide +kernel
theorem c2831tr_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831tr.values = true := by
  decide +kernel
theorem c2831t_closed : every (GhostNGram.checkLocal c2831M c2831S 1) c2831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2831tl c2831tr (by decide +kernel) c2831tl_closed c2831tr_closed
noncomputable def c2831 : VerifiedNonhalting4 := ⟨c2831M,
  GhostNGram.check_neverHalts c2831M c2831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2831t_closed)⟩
noncomputable def c2832M : Machine 4 := unpackMachine4 21313903487
noncomputable def c2832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fd00c43f130f7cfc3ff0c3c0003c0033f3ffc
noncomputable def c2832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3f2f0cfc3ffff7c32f3f43fd3ff40f2
noncomputable def c2832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2832tl c2832tr
noncomputable def c2832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2832t⟩
theorem c2832tl_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tl.values = true := by
  decide +kernel
theorem c2832tr_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832tr.values = true := by
  decide +kernel
theorem c2832t_closed : every (GhostNGram.checkLocal c2832M c2832S 1) c2832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2832tl c2832tr (by decide +kernel) c2832tl_closed c2832tr_closed
noncomputable def c2832 : VerifiedNonhalting4 := ⟨c2832M,
  GhostNGram.check_neverHalts c2832M c2832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2832t_closed)⟩
noncomputable def c2833M : Machine 4 := unpackMachine4 22593903487
noncomputable def c2833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43f130f7c3d33f0ffc0003c0030f0031
noncomputable def c2833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff0c80f20ff4ffdfff43f2
noncomputable def c2833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2833tl c2833tr
noncomputable def c2833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2833t⟩
theorem c2833tl_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tl.values = true := by
  decide +kernel
theorem c2833tr_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833tr.values = true := by
  decide +kernel
theorem c2833t_closed : every (GhostNGram.checkLocal c2833M c2833S 1) c2833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2833tl c2833tr (by decide +kernel) c2833tl_closed c2833tr_closed
noncomputable def c2833 : VerifiedNonhalting4 := ⟨c2833M,
  GhostNGram.check_neverHalts c2833M c2833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2833t_closed)⟩
noncomputable def c2834M : Machine 4 := unpackMachine4 853111487
noncomputable def c2834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4f3d00c4f3cfcf0c3df0f3cc030f03000003c00fc0033c
noncomputable def c2834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3cfc33333bccefccfc0efc380f2f0cbf32f3c80ce
noncomputable def c2834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2834tl c2834tr
noncomputable def c2834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2834t⟩
theorem c2834tl_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tl.values = true := by
  decide +kernel
theorem c2834tr_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834tr.values = true := by
  decide +kernel
theorem c2834t_closed : every (GhostNGram.checkLocal c2834M c2834S 1) c2834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2834tl c2834tr (by decide +kernel) c2834tl_closed c2834tr_closed
noncomputable def c2834 : VerifiedNonhalting4 := ⟨c2834M,
  GhostNGram.check_neverHalts c2834M c2834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2834t_closed)⟩
noncomputable def c2835M : Machine 4 := unpackMachine4 856311487
noncomputable def c2835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf4331fcf003130f4c3cf0f3f000003c00f300f3c
noncomputable def c2835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f33f3cfcce0338ccef0cfcf2f03bf32fcf7c3203cbf0e
noncomputable def c2835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2835tl c2835tr
noncomputable def c2835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2835t⟩
theorem c2835tl_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tl.values = true := by
  decide +kernel
theorem c2835tr_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835tr.values = true := by
  decide +kernel
theorem c2835t_closed : every (GhostNGram.checkLocal c2835M c2835S 1) c2835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2835tl c2835tr (by decide +kernel) c2835tl_closed c2835tr_closed
noncomputable def c2835 : VerifiedNonhalting4 := ⟨c2835M,
  GhostNGram.check_neverHalts c2835M c2835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2835t_closed)⟩
noncomputable def c2836M : Machine 4 := unpackMachine4 859511487
noncomputable def c2836tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c2836tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3dfcf003100f7c3d
noncomputable def c2836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2836tll c2836tlr
noncomputable def c2836trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03800e30380f2f0c8332fccbcf2
noncomputable def c2836trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccccce3c3bf0e033bcce
noncomputable def c2836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2836trl c2836trr
noncomputable def c2836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2836tl c2836tr
noncomputable def c2836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2836t⟩
theorem c2836tll_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tll.values = true := by
  decide +kernel
theorem c2836tlr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tlr.values = true := by
  decide +kernel
theorem c2836tl_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2836tll c2836tlr (by decide +kernel) c2836tll_closed c2836tlr_closed
theorem c2836trl_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836trl.values = true := by
  decide +kernel
theorem c2836trr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836trr.values = true := by
  decide +kernel
theorem c2836tr_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2836trl c2836trr (by decide +kernel) c2836trl_closed c2836trr_closed
theorem c2836t_closed : every (GhostNGram.checkLocal c2836M c2836S 1) c2836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2836tl c2836tr (by decide +kernel) c2836tl_closed c2836tr_closed
noncomputable def c2836 : VerifiedNonhalting4 := ⟨c2836M,
  GhostNGram.check_neverHalts c2836M c2836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2836t_closed)⟩
noncomputable def c2837M : Machine 4 := unpackMachine4 2113919487
noncomputable def c2837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4031c0c4c3dc0f0c3c0003c0000f3c3c
noncomputable def c2837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff3c8c3303cb0f233cbc33
noncomputable def c2837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2837tl c2837tr
noncomputable def c2837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2837t⟩
theorem c2837tl_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tl.values = true := by
  decide +kernel
theorem c2837tr_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837tr.values = true := by
  decide +kernel
theorem c2837t_closed : every (GhostNGram.checkLocal c2837M c2837S 1) c2837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2837tl c2837tr (by decide +kernel) c2837tl_closed c2837tr_closed
noncomputable def c2837 : VerifiedNonhalting4 := ⟨c2837M,
  GhostNGram.check_neverHalts c2837M c2837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2837t_closed)⟩
noncomputable def c2838M : Machine 4 := unpackMachine4 5953919487
noncomputable def c2838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8c3df0f4c32f0f00310003c0030f3031
noncomputable def c2838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff0cc00f33cbcf200cf00f
noncomputable def c2838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2838tl c2838tr
noncomputable def c2838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2838t⟩
theorem c2838tl_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tl.values = true := by
  decide +kernel
theorem c2838tr_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838tr.values = true := by
  decide +kernel
theorem c2838t_closed : every (GhostNGram.checkLocal c2838M c2838S 1) c2838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2838tl c2838tr (by decide +kernel) c2838tl_closed c2838tr_closed
noncomputable def c2838 : VerifiedNonhalting4 := ⟨c2838M,
  GhostNGram.check_neverHalts c2838M c2838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2838t_closed)⟩
noncomputable def c2839M : Machine 4 := unpackMachine4 12353919487
noncomputable def c2839tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2da6ac9ed000000214049774ab8c825dab8df109754ab8c8b697a57b42da423de5025b3d4996001c008d140000000800b1c0002008e100264f097549b7bc
noncomputable def c2839tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x278c5d4a009ab27528025459b4264b0001c080002147020099af752b7b657a5a5dedc9e9694026ae317564b0023c7402549af6dded3de9694d2c000702
noncomputable def c2839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 56572808989) c2839tll c2839tlr
noncomputable def c2839trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x38c5227000ab2489c00145901f1cd0002c2e164000b0b0009af489c002f48903000c52240f7b72d29aaded3d4a6ab7b65d29aa000590240c003248903
noncomputable def c2839trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x77752ab78dddf4aade37777a5d2dc9765d2adf25dcb4ab7f78d4ab287777ab2d23e384f52a6785908f50bc01cf51637009d2ac9ddddcf5239b
noncomputable def c2839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 30939534383) c2839trl c2839trr
noncomputable def c2839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 238574362962) c2839tl c2839tr
noncomputable def c2839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 2 6 0xab8cb4974ab2e319afd2a52a5267a5c9e95e3de5163d408f002000), (unpackWindows 12 2 6 0x777dedde38e125d8591cd64b34b009007000), c2839t⟩
theorem c2839tll_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tll.values = true := by
  decide +kernel
theorem c2839tlr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tlr.values = true := by
  decide +kernel
theorem c2839tl_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 56572808989) c2839tll c2839tlr (by decide +kernel) c2839tll_closed c2839tlr_closed
theorem c2839trl_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839trl.values = true := by
  decide +kernel
theorem c2839trr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839trr.values = true := by
  decide +kernel
theorem c2839tr_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 30939534383) c2839trl c2839trr (by decide +kernel) c2839trl_closed c2839trr_closed
theorem c2839t_closed : every (GhostNGram.checkLocal c2839M c2839S 1) c2839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 238574362962) c2839tl c2839tr (by decide +kernel) c2839tl_closed c2839tr_closed
noncomputable def c2839 : VerifiedNonhalting4 := ⟨c2839M,
  GhostNGram.check_neverHalts c2839M c2839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2839t_closed)⟩
noncomputable def c2840M : Machine 4 := unpackMachine4 14913919487
noncomputable def c2840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc33f0c80f203fc03130f4c3c0003c00f0f3c3d
noncomputable def c2840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2840t⟩
theorem c2840t_closed : every (GhostNGram.checkLocal c2840M c2840S 1) c2840t.values = true := by
  decide +kernel
noncomputable def c2840 : VerifiedNonhalting4 := ⟨c2840M,
  GhostNGram.check_neverHalts c2840M c2840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2840t_closed)⟩
noncomputable def c2841M : Machine 4 := unpackMachine4 16193919487
noncomputable def c2841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff03cbc3303fcc3df0f4c3c0003c0000c7c32
noncomputable def c2841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2841t⟩
theorem c2841t_closed : every (GhostNGram.checkLocal c2841M c2841S 1) c2841t.values = true := by
  decide +kernel
noncomputable def c2841 : VerifiedNonhalting4 := ⟨c2841M,
  GhostNGram.check_neverHalts c2841M c2841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2841t_closed)⟩
noncomputable def c2842M : Machine 4 := unpackMachine4 18753919487
noncomputable def c2842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0fff0c8c3df0f4c3c0003c0000c40f2
noncomputable def c2842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2842t⟩
theorem c2842t_closed : every (GhostNGram.checkLocal c2842M c2842S 1) c2842t.values = true := by
  decide +kernel
noncomputable def c2842 : VerifiedNonhalting4 := ⟨c2842M,
  GhostNGram.check_neverHalts c2842M c2842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2842t_closed)⟩
noncomputable def c2843M : Machine 4 := unpackMachine4 21313919487
noncomputable def c2843t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3fc30ff3c3fc00f2fc0f7f0323c0cc00313cff3f3fc00ff00000fc000303c0cff0f03d
noncomputable def c2843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2843t⟩
theorem c2843t_closed : every (GhostNGram.checkLocal c2843M c2843S 2) c2843t.values = true := by
  decide +kernel
noncomputable def c2843 : VerifiedNonhalting4 := ⟨c2843M,
  GhostNGram.check_neverHalts c2843M c2843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2843t_closed)⟩
noncomputable def c2844M : Machine 4 := unpackMachine4 22593919487
noncomputable def c2844tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe27cd6d40004d71281000155c4a04ed4800279d000f35c5a50003d57169400000000401a938000100000e0009a500000002281
noncomputable def c2844tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1dabaaeb1c0002eab89f01da013e69c076be6bac70000b894e08076800048b000f55d56d4ed4800038200000114e080003e6b89f
noncomputable def c2844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020745141) c2844tl c2844tr
noncomputable def c2844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2abacd7513e755c66b8804f5d56f9ac0010000), (unpackWindows 4 3 5 0x1da76a40038000), c2844t⟩
theorem c2844tl_closed : every (GhostNGram.checkLocal c2844M c2844S 2) c2844tl.values = true := by
  decide +kernel
theorem c2844tr_closed : every (GhostNGram.checkLocal c2844M c2844S 2) c2844tr.values = true := by
  decide +kernel
theorem c2844t_closed : every (GhostNGram.checkLocal c2844M c2844S 2) c2844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020745141) c2844tl c2844tr (by decide +kernel) c2844tl_closed c2844tr_closed
noncomputable def c2844 : VerifiedNonhalting4 := ⟨c2844M,
  GhostNGram.check_neverHalts c2844M c2844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2844t_closed)⟩
noncomputable def c2845M : Machine 4 := unpackMachine4 2334567487
noncomputable def c2845tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3300c03c033030cc03330300c030303c00000000c00000303c0c0
noncomputable def c2845tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fc033f0c0fcf03f030fc0ccf0f33c0c0f0c33cf0cf3f33c
noncomputable def c2845tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245820) c2845tlll c2845tllr
noncomputable def c2845tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fcfcff3c3fc0cff333fc3f3f3fcfcf33f03cfccf3f0c3fc
noncomputable def c2845tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331fccc7c3310ccc73331fc0c403310c0c730313c0c4c331
noncomputable def c2845tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c2845tlrl c2845tlrr
noncomputable def c2845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52476) c2845tll c2845tlr
noncomputable def c2845trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce3c338c0cef033830ce3f3cbfcf2033c83cf2cf3c800ce
noncomputable def c2845trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330cccffccecc0ccf0330f33b3cce03338cccef3338fcce
noncomputable def c2845trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c2845trll c2845trlr
noncomputable def c2845trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00f00c3cfcf3ff3cf300f3c3cff0f33cccff333cc3cf3cf3
noncomputable def c2845trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccfff33cf0cffc33f3ccf3cc3ff30ff0c3c330fccc3f30cf
noncomputable def c2845trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49935) c2845trrl c2845trrr
noncomputable def c2845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c2845trl c2845trr
noncomputable def c2845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2845tl c2845tr
noncomputable def c2845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2845t⟩
theorem c2845tlll_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tlll.values = true := by
  decide +kernel
theorem c2845tllr_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tllr.values = true := by
  decide +kernel
theorem c2845tll_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245820) c2845tlll c2845tllr (by decide +kernel) c2845tlll_closed c2845tllr_closed
theorem c2845tlrl_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tlrl.values = true := by
  decide +kernel
theorem c2845tlrr_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tlrr.values = true := by
  decide +kernel
theorem c2845tlr_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c2845tlrl c2845tlrr (by decide +kernel) c2845tlrl_closed c2845tlrr_closed
theorem c2845tl_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52476) c2845tll c2845tlr (by decide +kernel) c2845tll_closed c2845tlr_closed
theorem c2845trll_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845trll.values = true := by
  decide +kernel
theorem c2845trlr_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845trlr.values = true := by
  decide +kernel
theorem c2845trl_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c2845trll c2845trlr (by decide +kernel) c2845trll_closed c2845trlr_closed
theorem c2845trrl_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845trrl.values = true := by
  decide +kernel
theorem c2845trrr_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845trrr.values = true := by
  decide +kernel
theorem c2845trr_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49935) c2845trrl c2845trrr (by decide +kernel) c2845trrl_closed c2845trrr_closed
theorem c2845tr_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c2845trl c2845trr (by decide +kernel) c2845trl_closed c2845trr_closed
theorem c2845t_closed : every (GhostNGram.checkLocal c2845M c2845S 2) c2845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2845tl c2845tr (by decide +kernel) c2845tl_closed c2845tr_closed
noncomputable def c2845 : VerifiedNonhalting4 := ⟨c2845M,
  GhostNGram.check_neverHalts c2845M c2845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2845t_closed)⟩
noncomputable def c2846M : Machine 4 := unpackMachine4 2366567487
noncomputable def c2846tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1c35c0027d73c00050009f5cf0735c0027d73c1cd71f3e134d1c5d2000008200001df3e134d1c35c7cf84d340001c0002445145d2000008087174800002021835c000002000000000000800735c0000020000001f3e1080000073e109114
noncomputable def c2846tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x145c00087d24d71700021f490000000021404735c09f3db841cd7087cf6e1000003e10850171b60000245f0735c7cf84d6c70d71f3e135b1c6d80002cd4470d70021f5cf000070002cd440001cf84b3511c6d80002117c
noncomputable def c2846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 126838983087932) c2846tll c2846tlr
noncomputable def c2846trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6d84400002c8c01cd00001c2f00745f3e12c2c01d100000b0b6d84400002c2c000009f3d41f1cd70021f3d79c6d80027cf3600050021f3d780000842147026d83400027dc40000002147020001c009f3cd9c35c0087cf5e
noncomputable def c2846trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x73487cf721cd70d21f3dc870073427cf721cd7170000927f35c5c000849fcd70d09f3dc8735c3487cf85ccd71b09f3e1630073487cf85ccd71b0087d83f00735f3e170bcd71b0027d83f0000087cf854c05170000927f
noncomputable def c2846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 481641927547951) c2846trl c2846trr
noncomputable def c2846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1979979964273) c2846tl c2846tr
noncomputable def c2846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x1f3e10087c009f21f3c27cf00020f842000080000), (unpackWindows 12 3 6 0x70d70735c35c6dc6d835c5c051700050d70d6d83401cd0001c0000), c2846t⟩
theorem c2846tll_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846tll.values = true := by
  decide +kernel
theorem c2846tlr_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846tlr.values = true := by
  decide +kernel
theorem c2846tl_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 126838983087932) c2846tll c2846tlr (by decide +kernel) c2846tll_closed c2846tlr_closed
theorem c2846trl_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846trl.values = true := by
  decide +kernel
theorem c2846trr_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846trr.values = true := by
  decide +kernel
theorem c2846tr_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 481641927547951) c2846trl c2846trr (by decide +kernel) c2846trl_closed c2846trr_closed
theorem c2846t_closed : every (GhostNGram.checkLocal c2846M c2846S 2) c2846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1979979964273) c2846tl c2846tr (by decide +kernel) c2846tl_closed c2846tr_closed
noncomputable def c2846 : VerifiedNonhalting4 := ⟨c2846M,
  GhostNGram.check_neverHalts c2846M c2846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2846t_closed)⟩
noncomputable def c2847M : Machine 4 := unpackMachine4 4865775487
noncomputable def c2847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7cfc00c7c3c0000c0030f0cfc
noncomputable def c2847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0cf0f2c03703203c8cf2
noncomputable def c2847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2847tl c2847tr
noncomputable def c2847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2847t⟩
theorem c2847tl_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tl.values = true := by
  decide +kernel
theorem c2847tr_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847tr.values = true := by
  decide +kernel
theorem c2847t_closed : every (GhostNGram.checkLocal c2847M c2847S 1) c2847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2847tl c2847tr (by decide +kernel) c2847tl_closed c2847tr_closed
noncomputable def c2847 : VerifiedNonhalting4 := ⟨c2847M,
  GhostNGram.check_neverHalts c2847M c2847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2847t_closed)⟩
noncomputable def c2848M : Machine 4 := unpackMachine4 4865815487
noncomputable def c2848tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3400fc0c3f000313c000003c000003000cc000303c
noncomputable def c2848tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00f0c0ccf0330c03fc032f0034300d300c800f2
noncomputable def c2848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2848tl c2848tr
noncomputable def c2848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 5 3 2 0xf0fc300), c2848t⟩
theorem c2848tl_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tl.values = true := by
  decide +kernel
theorem c2848tr_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848tr.values = true := by
  decide +kernel
theorem c2848t_closed : every (GhostNGram.checkLocal c2848M c2848S 2) c2848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2848tl c2848tr (by decide +kernel) c2848tl_closed c2848tr_closed
noncomputable def c2848 : VerifiedNonhalting4 := ⟨c2848M,
  GhostNGram.check_neverHalts c2848M c2848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2848t_closed)⟩
noncomputable def c2849M : Machine 4 := unpackMachine4 4865839487
noncomputable def c2849t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03fc032003c8f0330c3f000310000330000c0f3c00d
noncomputable def c2849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3f00), c2849t⟩
theorem c2849t_closed : every (GhostNGram.checkLocal c2849M c2849S 2) c2849t.values = true := by
  decide +kernel
noncomputable def c2849 : VerifiedNonhalting4 := ⟨c2849M,
  GhostNGram.check_neverHalts c2849M c2849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2849t_closed)⟩
noncomputable def c2850M : Machine 4 := unpackMachine4 4865895487
noncomputable def c2850tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22813b74000b2740768059e68bd12002db32f4480029e4a25a01679a017a678fba4a5e99e3ee90003800289400000000401ba3800010000019e3ee70003800b6c4
noncomputable def c2850tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb8b3ca3fbd2e2cf28fc0768000d2f01e2000162e899800058ba25a00034bc000004538205e801653c8edd0000382000e2cf1ed6f448b3c7b54b740000e0a97a00594f2
noncomputable def c2850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1296274828445) c2850tl c2850tr
noncomputable def c2850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x167801640010000), (unpackWindows 11 3 5 0x96e8edd5e97002f4bd017a512d01db7a240038000), c2850t⟩
theorem c2850tl_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850tl.values = true := by
  decide +kernel
theorem c2850tr_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850tr.values = true := by
  decide +kernel
theorem c2850t_closed : every (GhostNGram.checkLocal c2850M c2850S 2) c2850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1296274828445) c2850tl c2850tr (by decide +kernel) c2850tl_closed c2850tr_closed
noncomputable def c2850 : VerifiedNonhalting4 := ⟨c2850M,
  GhostNGram.check_neverHalts c2850M c2850S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2850t_closed)⟩
noncomputable def c2851M : Machine 4 := unpackMachine4 4865911487
noncomputable def c2851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7cfc00c7c3c0000c0030f0cfc
noncomputable def c2851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcf2f0cf0f2c0f703203c8cf2
noncomputable def c2851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2851tl c2851tr
noncomputable def c2851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2851t⟩
theorem c2851tl_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tl.values = true := by
  decide +kernel
theorem c2851tr_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851tr.values = true := by
  decide +kernel
theorem c2851t_closed : every (GhostNGram.checkLocal c2851M c2851S 1) c2851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2851tl c2851tr (by decide +kernel) c2851tl_closed c2851tr_closed
noncomputable def c2851 : VerifiedNonhalting4 := ⟨c2851M,
  GhostNGram.check_neverHalts c2851M c2851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2851t_closed)⟩
noncomputable def c2852M : Machine 4 := unpackMachine4 6145783487
noncomputable def c2852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f003103c4c3c0000cc0f300cfc
noncomputable def c2852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffcb033f0cc3f23c37f0d03c8ff2
noncomputable def c2852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2852tl c2852tr
noncomputable def c2852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2852t⟩
theorem c2852tl_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tl.values = true := by
  decide +kernel
theorem c2852tr_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852tr.values = true := by
  decide +kernel
theorem c2852t_closed : every (GhostNGram.checkLocal c2852M c2852S 1) c2852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2852tl c2852tr (by decide +kernel) c2852tl_closed c2852tr_closed
noncomputable def c2852 : VerifiedNonhalting4 := ⟨c2852M,
  GhostNGram.check_neverHalts c2852M c2852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2852t_closed)⟩
noncomputable def c2853M : Machine 4 := unpackMachine4 6145791487
noncomputable def c2853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc37cfc00c703130f3c3c0000cc0f300cfc
noncomputable def c2853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cb033f0cf0f23c37f0d03c8cf2
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2853t⟩
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tl.values = true := by
  decide +kernel
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853tr.values = true := by
  decide +kernel
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 1) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 6145815487
noncomputable def c2854tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f03fc03ff00303c3f30033c0000000c003c300f3c0
noncomputable def c2854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc3f0d003cbc033000c4330d0c3f00cfc0f3f00f0d
noncomputable def c2854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c2854tll c2854tlr
noncomputable def c2854trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333ccff33303cfc0f33cccfcf333f0cfc3330cccc3f33
noncomputable def c2854trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc3c330f3cc3c3f0ff3fccf00f30fcfc3f333fccfc0f
noncomputable def c2854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c2854trl c2854trr
noncomputable def c2854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248883) c2854tl c2854tr
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2854t⟩
theorem c2854tll_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tll.values = true := by
  decide +kernel
theorem c2854tlr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tlr.values = true := by
  decide +kernel
theorem c2854tl_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c2854tll c2854tlr (by decide +kernel) c2854tll_closed c2854tlr_closed
theorem c2854trl_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854trl.values = true := by
  decide +kernel
theorem c2854trr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854trr.values = true := by
  decide +kernel
theorem c2854tr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c2854trl c2854trr (by decide +kernel) c2854trl_closed c2854trr_closed
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248883) c2854tl c2854tr (by decide +kernel) c2854tl_closed c2854tr_closed
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 6145823487
noncomputable def c2855tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0330fc3400f2030343cfc000c4330d0f0f0ffc00c0f0fcc000000f0c03cf0030fc
noncomputable def c2855tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3cff0f3c03fc3f3f3fccfc0ff03cfcf333fccfc333f30ccfc333cccfccf3
noncomputable def c2855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2855tl c2855tr
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2855t⟩
theorem c2855tl_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855tl.values = true := by
  decide +kernel
theorem c2855tr_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855tr.values = true := by
  decide +kernel
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 2) c2855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2855tl c2855tr (by decide +kernel) c2855tl_closed c2855tr_closed
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 6145855487
noncomputable def c2856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f03c8f3dfcf703300c4cfcf3f3cc00000cc030f033d
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2856t⟩
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  decide +kernel
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 6145871487
noncomputable def c2857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cfcf3f0c3c0000cc0f303c3c
noncomputable def c2857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033f0cccf23cf7f3d03cbcf2
noncomputable def c2857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2857tl c2857tr
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2857t⟩
theorem c2857tl_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tl.values = true := by
  decide +kernel
theorem c2857tr_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tr.values = true := by
  decide +kernel
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2857tl c2857tr (by decide +kernel) c2857tl_closed c2857tr_closed
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 9985799487
noncomputable def c2858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c340f230340310cc430d33f0c3c3cf03c00000cc03f00ffc
noncomputable def c2858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0fcfcfff3fc3f0f3f3cff33f0cf33303cc3f3
noncomputable def c2858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2858tl c2858tr
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2858t⟩
theorem c2858tl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tl.values = true := by
  decide +kernel
theorem c2858tr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tr.values = true := by
  decide +kernel
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2858tl c2858tr (by decide +kernel) c2858tl_closed c2858tr_closed
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 9985815487
noncomputable def c2859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc3330340f2f0cccfc00c4c3c000003c03f000d
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2859t⟩
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  decide +kernel
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 9985823487
noncomputable def c2860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30340f2f0cc0310000c3c33f000d
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2860t⟩
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  decide +kernel
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 9985839487
noncomputable def c2861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f03cbc33003c0310000c3c33f0c0d
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2861t⟩
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  decide +kernel
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 9985895487
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf4ffc00c43313cf00fc00000c030f0cfc
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc0f3c3ff0ffccfcf33cf40f2f0ccc0f
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 9985903487
noncomputable def c2863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43f130f4f3d33f0ffc0000c3c3cf0031
noncomputable def c2863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcf30fcbc33fccfff3
noncomputable def c2863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2863tl c2863tr
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2863t⟩
theorem c2863tl_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863tl.values = true := by
  decide +kernel
theorem c2863tr_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863tr.values = true := by
  decide +kernel
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2863tl c2863tr (by decide +kernel) c2863tl_closed c2863tr_closed
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 9985919487
noncomputable def c2864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40310cc4cfc0000c3c3cf0ffc
noncomputable def c2864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff0f033fcf303cbc33fccfc0f
noncomputable def c2864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2864tl c2864tr
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2864t⟩
theorem c2864tl_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tl.values = true := by
  decide +kernel
theorem c2864tr_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tr.values = true := by
  decide +kernel
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2864tl c2864tr (by decide +kernel) c2864tl_closed c2864tr_closed
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 11284967487
noncomputable def c2865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc330038c0ef0cccfc00c4c3c000003c03f00f2
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2865t⟩
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  decide +kernel
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 11316967487
noncomputable def c2866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ffc00c43313cf00fc00000c030f0cfc
noncomputable def c2866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc0f3c3ff0ffccfcf330f8f3ef0ccc0f
noncomputable def c2866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2866tl c2866tr
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2866t⟩
theorem c2866tl_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tl.values = true := by
  decide +kernel
theorem c2866tr_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tr.values = true := by
  decide +kernel
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2866tl c2866tr (by decide +kernel) c2866tl_closed c2866tr_closed
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 12545767487
noncomputable def c2867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23ff00310cc4f3c00000c030f0cfc
noncomputable def c2867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03cf0ffc3c00ff0cff33f3ccc0f
noncomputable def c2867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2867tl c2867tr
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2867t⟩
theorem c2867tl_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tl.values = true := by
  decide +kernel
theorem c2867tr_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tr.values = true := by
  decide +kernel
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2867tl c2867tr (by decide +kernel) c2867tl_closed c2867tr_closed
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 15105799487
noncomputable def c2868tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c0f00fc0ff00cc00003c00fc03cc0
noncomputable def c2868tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dfff00310cc7cfc3cf3f3c33f0ffc
noncomputable def c2868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2868tll c2868tlr
noncomputable def c2868trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0cf333fccc0f20c34f0dfc37033
noncomputable def c2868trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f3cc3f3cfcfc3f
noncomputable def c2868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c2868trl c2868trr
noncomputable def c2868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2868tl c2868tr
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2868t⟩
theorem c2868tll_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tll.values = true := by
  decide +kernel
theorem c2868tlr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tlr.values = true := by
  decide +kernel
theorem c2868tl_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2868tll c2868tlr (by decide +kernel) c2868tll_closed c2868tlr_closed
theorem c2868trl_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868trl.values = true := by
  decide +kernel
theorem c2868trr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868trr.values = true := by
  decide +kernel
theorem c2868tr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c2868trl c2868trr (by decide +kernel) c2868trl_closed c2868trr_closed
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2868tl c2868tr (by decide +kernel) c2868tl_closed c2868tr_closed
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 15105815487
noncomputable def c2869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc3330fc0f23037c0d30cfcfc03f0cfc30f0000f00003cf0f0031
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2869t⟩
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  decide +kernel
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 15105823487
noncomputable def c2870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3f3037c0d03cbcfc00c4c3c0003c0033f000d
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2870t⟩
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  decide +kernel
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 15105839487
noncomputable def c2871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc4ffcfff0cfc3cf3f3cf3f0c3c0303cc03c000003003c00fc03c3c
noncomputable def c2871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fff3f00fff33f3ccc3f00cff0d03cbc0d0034c0d3c37c33
noncomputable def c2871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2871tl c2871tr
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2871t⟩
theorem c2871tl_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tl.values = true := by
  decide +kernel
theorem c2871tr_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tr.values = true := by
  decide +kernel
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2871tl c2871tr (by decide +kernel) c2871tl_closed c2871tr_closed
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 15105895487
noncomputable def c2872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc0f230f7c3df0cccfcf3f0c3c0003c0003f0031
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2872t⟩
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  decide +kernel
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 15105903487
noncomputable def c2873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfff00310fc4cfcf3f0c3c0003c00f0f0ffc
noncomputable def c2873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3f2f0cfc3f3ff7ffd33f7cfd0ff40f2
noncomputable def c2873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2873tl c2873tr
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2873t⟩
theorem c2873tl_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tl.values = true := by
  decide +kernel
theorem c2873tr_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tr.values = true := by
  decide +kernel
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2873tl c2873tr (by decide +kernel) c2873tl_closed c2873tr_closed
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 15105919487
noncomputable def c2874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff0cfc3d03cbc3f00c4cfcf3f0c3c0003c00f0f0c3d
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2874t⟩
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  decide +kernel
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 17665815487
noncomputable def c2875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f00fc33f0c3c0003c0000f3c3c
noncomputable def c2875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fc0f23037c0df0c8c33
noncomputable def c2875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2875tl c2875tr
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2875t⟩
theorem c2875tl_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tl.values = true := by
  decide +kernel
theorem c2875tr_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tr.values = true := by
  decide +kernel
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2875tl c2875tr (by decide +kernel) c2875tl_closed c2875tr_closed
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 17665823487
noncomputable def c2876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0ffc323037c0d03cbcfc00c4c3c0003c0033f000d
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2876t⟩
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  decide +kernel
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 17665839487
noncomputable def c2877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f03c8c32f0cbc333037cfc00c4c3c0003c0033f3c0d
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2877t⟩
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  decide +kernel
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 17665895487
noncomputable def c2878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f03cbc3df0cbc3300c4cfcf3f0c3c0003c0003f0c3d
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2878t⟩
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  decide +kernel
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 22785815487
noncomputable def c2879tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf34fcd3ff00313334f3c33f0c3c00003000cf03fc
noncomputable def c2879tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcff3ffcccf3f0cff33f3cfc3f
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2879t⟩
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tl.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879tr.values = true := by
  decide +kernel
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 22785823487
noncomputable def c2880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd00c430d3334cfc0000c3c3cf0ffc
noncomputable def c2880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffff3f0cff33f3cfc3f
noncomputable def c2880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2880tl c2880tr
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2880t⟩
theorem c2880tl_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880tl.values = true := by
  decide +kernel
theorem c2880tr_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880tr.values = true := by
  decide +kernel
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2880tl c2880tr (by decide +kernel) c2880tl_closed c2880tr_closed
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 22785839487
noncomputable def c2881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80f13334fcd33f0ffc0000c3c3cf0031
noncomputable def c2881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c2881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2881tl c2881tr
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2881t⟩
theorem c2881tl_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tl.values = true := by
  decide +kernel
theorem c2881tr_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tr.values = true := by
  decide +kernel
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2881tl c2881tr (by decide +kernel) c2881tl_closed c2881tr_closed
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 22785895487
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff4ffc00c43313cf0cfc00003c030f03fc
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff303cbc33fccfc3f
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 22785903487
noncomputable def c2883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff0fc8ffd03cbc3333f40310fc4cfc0000c3c3ff03fd
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2883t⟩
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  decide +kernel
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 22785919487
noncomputable def c2884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3fff0cc0f20fcbc3f33f40310fc4cfc0000c3c3ff0ffd
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2884t⟩
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  decide +kernel
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 24084967487
noncomputable def c2885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33383ce3ff003103c8f3c33f0c3c00003000cf03fc
noncomputable def c2885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3fcff3ffcccf3f0cff33f3cfc3f
noncomputable def c2885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2885tl c2885tr
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2885t⟩
theorem c2885tl_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tl.values = true := by
  decide +kernel
theorem c2885tr_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tr.values = true := by
  decide +kernel
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2885tl c2885tr (by decide +kernel) c2885tl_closed c2885tr_closed
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 24094567487
noncomputable def c2886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce00c40f23338cfc0000c3c3cf0ffc
noncomputable def c2886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ffccfcf3ffcc33f
noncomputable def c2886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2886tl c2886tr
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2886t⟩
theorem c2886tl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tl.values = true := by
  decide +kernel
theorem c2886tr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tr.values = true := by
  decide +kernel
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2886tl c2886tr (by decide +kernel) c2886tl_closed c2886tr_closed
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 24116967487
noncomputable def c2887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233f8ffc00c43313cf0cfc00003c030f03fc
noncomputable def c2887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff3cfff33ffbc33fccfc3f
noncomputable def c2887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2887tl c2887tr
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2887t⟩
theorem c2887tl_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tl.values = true := by
  decide +kernel
theorem c2887tr_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tr.values = true := by
  decide +kernel
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2887tl c2887tr (by decide +kernel) c2887tl_closed c2887tr_closed
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 24126567487
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffffff0fcffef0cfcff0fc803103c8cfc0000c3c3ff0cfe
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 25345767487
noncomputable def c2889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0310cc40f23cf0cfc00003c030f0ffc
noncomputable def c2889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3ff3cc3f3ffcccff
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2889t⟩
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tl.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tr.values = true := by
  decide +kernel
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 1108991487
noncomputable def c2890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc03203cb00e00c400d0000c0030f0ccd
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c2890t⟩
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  decide +kernel
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 1112191487
noncomputable def c2891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33343313cc40310000c3c3cf0c31
noncomputable def c2891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccc0ce03cb00ecc3b0ce
noncomputable def c2891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2891tl c2891tr
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2891t⟩
theorem c2891tl_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tl.values = true := by
  decide +kernel
theorem c2891tr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tr.values = true := by
  decide +kernel
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2891tl c2891tr (by decide +kernel) c2891tl_closed c2891tr_closed
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 1140991487
noncomputable def c2892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333340f2c0f80310000cc030f030d
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2892t⟩
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  decide +kernel
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 2369799487
noncomputable def c2893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33c03ccf203cb0f2f3cb0313337c3c0000c3c00c7ccd
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2893t⟩
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  decide +kernel
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 4929799487
noncomputable def c2894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd00340f1c3c700d00c4cfcf3f0c3c0000c00f0f3031
noncomputable def c2894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300ff03c0333fcbff2f0cfcf20fcb0f2c0c80f233cb3f2
noncomputable def c2894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2894tl c2894tr
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2894t⟩
theorem c2894tl_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894tl.values = true := by
  decide +kernel
theorem c2894tr_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894tr.values = true := by
  decide +kernel
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2894tl c2894tr (by decide +kernel) c2894tl_closed c2894tr_closed
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 8769799487
noncomputable def c2895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03fc0f00cc0f20fcbc33003403103c4c3c0000c0033f0ccd
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2895t⟩
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  decide +kernel
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 12609799487
noncomputable def c2896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f00f303fc3300ccc33003c0f20334ccd00c400030f0cfc03c43f2
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2896t⟩
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  decide +kernel
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 21569799487
noncomputable def c2897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00c43f10c34cfc0000cc030f0ffc
noncomputable def c2897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3f30fcbc3303cf03f
noncomputable def c2897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2897tl c2897tr
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2897t⟩
theorem c2897tl_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tl.values = true := by
  decide +kernel
theorem c2897tr_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tr.values = true := by
  decide +kernel
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2897tl c2897tr (by decide +kernel) c2897tl_closed c2897tr_closed
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 25409799487
noncomputable def c2898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ccd0f340f23ff00310000c3c33f03f1
noncomputable def c2898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff33cc3f3c0fccff
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2898t⟩
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tl.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tr.values = true := by
  decide +kernel
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 1089815487
noncomputable def c2899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfcf33fcff3303cbc3333cc3cd00c4ccd0cf00000c00c3c3cf0fcd
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2899t⟩
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  decide +kernel
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 1089823487
noncomputable def c2900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff303cbc33fccc30d3334f3c0000c3c00c4fcd
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2900t⟩
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  decide +kernel
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 1093031487
noncomputable def c2901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf30c38fcd03cbc330cc4f3c00c43c000000c030f0ccd
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2901t⟩
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  decide +kernel
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 1099431487
noncomputable def c2902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3303c830e00c400030f0ccd
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2902t⟩
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  decide +kernel
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 1109031487
noncomputable def c2903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff30c3bc33fcccccd3f34f3c0000c3c00c40f2
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2903t⟩
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  decide +kernel
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 1112231487
noncomputable def c2904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff30c3bc33fcccccd3f34f3c0000c3c00c40f2
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2904t⟩
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  decide +kernel
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 1131431487
noncomputable def c2905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3ef0cc33e33cbcf23cf8ccdf337c3c0000c3c00c40f2
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2905t⟩
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  decide +kernel
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 1141031487
noncomputable def c2906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0cc0f20cfbf3333340310cc4c3c00000c03cf0fcd
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2906t⟩
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  decide +kernel
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 1147431487
noncomputable def c2907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff30cfbc33fcccccd3f34f3c0000c3c00c40f2
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2907t⟩
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  decide +kernel
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 2369839487
noncomputable def c2908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3cfff3f0ccfcd03cbf330cc4f3c00c43c000000c030f0ccd
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2908t⟩
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  decide +kernel
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 3649839487
noncomputable def c2909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf33703103c70f133f3cfc0000c3cf0f0031
noncomputable def c2909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f3fcbff233cbcf20fcbc33
noncomputable def c2909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2909tl c2909tr
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2909t⟩
theorem c2909tl_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tl.values = true := by
  decide +kernel
theorem c2909tr_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tr.values = true := by
  decide +kernel
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2909tl c2909tr (by decide +kernel) c2909tl_closed c2909tr_closed
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 4929839487
noncomputable def c2910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f03cbc3300c400030f0ccd
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2910t⟩
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  decide +kernel
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 8769839487
noncomputable def c2911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc30ff0cff33f3ccccd3f34f3c0000c3c00c40f2
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2911t⟩
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  decide +kernel
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 10049839487
noncomputable def c2912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc30ff0cff33f3ccccd3f34f3c0000c3c00c40f2
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2912t⟩
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  decide +kernel
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 12609839487
noncomputable def c2913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc80333334fcd03c8ffc00c4f3c0000c3c33f00f1
noncomputable def c2913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30f3c3ff0f003cc0ffccfcf3ffcfc0f
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2913t⟩
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tl.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tr.values = true := by
  decide +kernel
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 15169839487
noncomputable def c2914tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cc03f03fc03c03f000000c00f000cc0
noncomputable def c2914tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0340f10034c0d3ff3ffcfcf0cfcf3f0031
noncomputable def c2914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2914tll c2914tlr
noncomputable def c2914trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0f20fc8033f334fcd3c37f0d3337fcd
noncomputable def c2914trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcf3ffcffcff30ffc3ff3cfff300fc33f
noncomputable def c2914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2914trl c2914trr
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2914t⟩
theorem c2914tll_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tll.values = true := by
  decide +kernel
theorem c2914tlr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tlr.values = true := by
  decide +kernel
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2914tll c2914tlr (by decide +kernel) c2914tll_closed c2914tlr_closed
theorem c2914trl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914trl.values = true := by
  decide +kernel
theorem c2914trr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914trr.values = true := by
  decide +kernel
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2914trl c2914trr (by decide +kernel) c2914trl_closed c2914trr_closed
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 17729839487
noncomputable def c2915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3333cbcf20cfcccdf337c3c0000c3c00c40f2
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2915t⟩
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  decide +kernel
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 19009839487
noncomputable def c2916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcd03c83cd3337ccd3f34ffc00c4f3c0000c3c33f00f1
noncomputable def c2916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3ff0fc33ffcffcf33fcff33f0cc33333cfff3
noncomputable def c2916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2916tl c2916tr
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2916t⟩
theorem c2916tl_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tl.values = true := by
  decide +kernel
theorem c2916tr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tr.values = true := by
  decide +kernel
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2916tl c2916tr (by decide +kernel) c2916tl_closed c2916tr_closed
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 21569839487
noncomputable def c2917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc33ffccc0f2f0cfcf333340310cc4c3c00000c03cf0fcd
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2917t⟩
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  decide +kernel
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 22849839487
noncomputable def c2918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80f13334fcd33f0ffc0000c3c3cf0031
noncomputable def c2918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0cfff3ff3ffff3f0cff33f3cfc3f
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2918t⟩
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tl.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tr.values = true := by
  decide +kernel
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 24129839487
noncomputable def c2919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcc33ff0cff33f3ccccd3f34f3c0000c3c00c40f2
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2919t⟩
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  decide +kernel
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 25409839487
noncomputable def c2920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbc333334fcd03c8ffc00c4f3c0000c3c33f03f1
noncomputable def c2920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffc3f0cfc3f303cfcf3ffcff3f
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2920t⟩
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tl.values = true := by
  decide +kernel
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tr.values = true := by
  decide +kernel
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 1109063487
noncomputable def c2921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00c7c31f0f4f3c0000c3c0cf3f3c
noncomputable def c2921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f33bc3333cc0f20ff4ffdfff4cce
noncomputable def c2921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2921tl c2921tr
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2921t⟩
theorem c2921tl_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tl.values = true := by
  decide +kernel
theorem c2921tr_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tr.values = true := by
  decide +kernel
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2921tl c2921tr (by decide +kernel) c2921tl_closed c2921tr_closed
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 1112263487
noncomputable def c2922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4f3dffc7cf13fc7c3dfcc7c310cc4f3c0000c3c00c4cf1
noncomputable def c2922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccfceff3bf33f3380f23338ffd33f7cfdfff43ce
noncomputable def c2922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2922tl c2922tr
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2922t⟩
theorem c2922tl_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tl.values = true := by
  decide +kernel
theorem c2922tr_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tr.values = true := by
  decide +kernel
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2922tl c2922tr (by decide +kernel) c2922tl_closed c2922tr_closed
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 1144263487
noncomputable def c2923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3303c8ffdfff4cfef3f7c3d33f40310000c3cf0c43fd
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2923t⟩
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  decide +kernel
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 12609879487
noncomputable def c2924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc330fc8033003c0f133f4cfc0000c3c00c40f2
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2924t⟩
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  decide +kernel
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 25409879487
noncomputable def c2925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c83f133f4ffc0000c3c33f0031
noncomputable def c2925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c2925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2925tl c2925tr
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2925t⟩
theorem c2925tl_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tl.values = true := by
  decide +kernel
theorem c2925tr_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tr.values = true := by
  decide +kernel
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2925tl c2925tr (by decide +kernel) c2925tl_closed c2925tr_closed
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 3649895487
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d0cf43fc00c43313f00c3c00000c03300f3c
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3ff33f3cfff33ff40f2c3f4cfdcff7c33
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 8769895487
noncomputable def c2927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40310cc4cfd0cf0f3c00003c030f03fc
noncomputable def c2927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fcfff3333ccf303cbc33fccfcf3
noncomputable def c2927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2927tl c2927tr
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2927t⟩
theorem c2927tl_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tl.values = true := by
  decide +kernel
theorem c2927tr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tr.values = true := by
  decide +kernel
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2927tl c2927tr (by decide +kernel) c2927tl_closed c2927tr_closed
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 10049895487
noncomputable def c2928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40310cc4f3c00000c030f03fc
noncomputable def c2928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333ff333ff40f2f0cfcf3
noncomputable def c2928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2928tl c2928tr
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2928t⟩
theorem c2928tl_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tl.values = true := by
  decide +kernel
theorem c2928tr_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tr.values = true := by
  decide +kernel
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2928tl c2928tr (by decide +kernel) c2928tl_closed c2928tr_closed
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 12609895487
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f200ccffd03c4cfd03c83fc3ff0f3c0000c3c33f0031
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3c3ff0ff33cc0ff03fff3fccfcf3003c30f
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 15169895487
noncomputable def c2930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc0f233f7cfdf0ccffcfff3c3c0000c3c0ff0031
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2930t⟩
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  decide +kernel
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
