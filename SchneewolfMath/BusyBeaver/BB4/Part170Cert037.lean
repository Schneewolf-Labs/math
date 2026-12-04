import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c2627M : Machine 4 := unpackMachine4 23887365397
noncomputable def c2627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c833f2cc0c8f0f2033c80fcc003c4c0cc000c003f00cf300ff1
noncomputable def c2627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc0f3f303fcccff300cc33330c03833ce0ff380f33
noncomputable def c2627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2627tl c2627tr
noncomputable def c2627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2627t⟩
theorem c2627tl_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627tl.values = true := by
  decide +kernel
theorem c2627tr_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627tr.values = true := by
  decide +kernel
theorem c2627t_closed : every (GhostNGram.checkLocal c2627M c2627S 2) c2627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2627tl c2627tr (by decide +kernel) c2627tl_closed c2627tr_closed
noncomputable def c2627 : VerifiedNonhalting4 := ⟨c2627M,
  GhostNGram.check_neverHalts c2627M c2627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2627t_closed)⟩
noncomputable def c2628M : Machine 4 := unpackMachine4 847429437
noncomputable def c2628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc0f30c38c32303b30ec3c70fc03c4c3c00c3c3003f0ccd
noncomputable def c2628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2628t⟩
theorem c2628t_closed : every (GhostNGram.checkLocal c2628M c2628S 1) c2628t.values = true := by
  decide +kernel
noncomputable def c2628 : VerifiedNonhalting4 := ⟨c2628M,
  GhostNGram.check_neverHalts c2628M c2628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2628t_closed)⟩
noncomputable def c2629M : Machine 4 := unpackMachine4 847493437
noncomputable def c2629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc3f0cfcf3f3c3c00c3c3030f00fc
noncomputable def c2629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f3f4c32303b0f13ff3ffc03c4cfd
noncomputable def c2629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2629tl c2629tr
noncomputable def c2629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2629t⟩
theorem c2629tl_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tl.values = true := by
  decide +kernel
theorem c2629tr_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629tr.values = true := by
  decide +kernel
theorem c2629t_closed : every (GhostNGram.checkLocal c2629M c2629S 1) c2629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2629tl c2629tr (by decide +kernel) c2629tl_closed c2629tr_closed
noncomputable def c2629 : VerifiedNonhalting4 := ⟨c2629M,
  GhostNGram.check_neverHalts c2629M c2629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2629t_closed)⟩
noncomputable def c2630M : Machine 4 := unpackMachine4 2127365557
noncomputable def c2630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff33b033303bff130c8ccecfc70f10fc70fc00c00fc03c4ff1
noncomputable def c2630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2630t⟩
theorem c2630t_closed : every (GhostNGram.checkLocal c2630M c2630S 1) c2630t.values = true := by
  decide +kernel
noncomputable def c2630 : VerifiedNonhalting4 := ⟨c2630M,
  GhostNGram.check_neverHalts c2630M c2630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2630t_closed)⟩
noncomputable def c2631M : Machine 4 := unpackMachine4 3407365557
noncomputable def c2631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fccec0ccc0effc4c32333b3f1c3c43f100c403003f30fc03c4ff1
noncomputable def c2631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2631t⟩
theorem c2631t_closed : every (GhostNGram.checkLocal c2631M c2631S 1) c2631t.values = true := by
  decide +kernel
noncomputable def c2631 : VerifiedNonhalting4 := ⟨c2631M,
  GhostNGram.check_neverHalts c2631M c2631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2631t_closed)⟩
noncomputable def c2632M : Machine 4 := unpackMachine4 4687365557
noncomputable def c2632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40fc00c00f0c3c30fc
noncomputable def c2632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0ccc0effc403230c8cce
noncomputable def c2632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2632tl c2632tr
noncomputable def c2632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2632t⟩
theorem c2632tl_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tl.values = true := by
  decide +kernel
theorem c2632tr_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632tr.values = true := by
  decide +kernel
theorem c2632t_closed : every (GhostNGram.checkLocal c2632M c2632S 1) c2632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2632tl c2632tr (by decide +kernel) c2632tl_closed c2632tr_closed
noncomputable def c2632 : VerifiedNonhalting4 := ⟨c2632M,
  GhostNGram.check_neverHalts c2632M c2632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2632t_closed)⟩
noncomputable def c2633M : Machine 4 := unpackMachine4 5967365557
noncomputable def c2633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c033c0cccce30c8c0ef338ff10fc73f103c403003f30fcc3c7ff1
noncomputable def c2633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2633t⟩
theorem c2633t_closed : every (GhostNGram.checkLocal c2633M c2633S 1) c2633t.values = true := by
  decide +kernel
noncomputable def c2633 : VerifiedNonhalting4 := ⟨c2633M,
  GhostNGram.check_neverHalts c2633M c2633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2633t_closed)⟩
noncomputable def c2634M : Machine 4 := unpackMachine4 17487365557
noncomputable def c2634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ff33b033303bff130c8ccecfc70f10fc70fc00c00fc03c4ff1
noncomputable def c2634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2634t⟩
theorem c2634t_closed : every (GhostNGram.checkLocal c2634M c2634S 1) c2634t.values = true := by
  decide +kernel
noncomputable def c2634 : VerifiedNonhalting4 := ⟨c2634M,
  GhostNGram.check_neverHalts c2634M c2634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2634t_closed)⟩
noncomputable def c2635M : Machine 4 := unpackMachine4 22607365557
noncomputable def c2635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f100c00fcc3f30f1
noncomputable def c2635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec0cfc0effc4c323038cce
noncomputable def c2635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2635tl c2635tr
noncomputable def c2635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2635t⟩
theorem c2635tl_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tl.values = true := by
  decide +kernel
theorem c2635tr_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635tr.values = true := by
  decide +kernel
theorem c2635t_closed : every (GhostNGram.checkLocal c2635M c2635S 1) c2635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2635tl c2635tr (by decide +kernel) c2635tl_closed c2635tr_closed
noncomputable def c2635 : VerifiedNonhalting4 := ⟨c2635M,
  GhostNGram.check_neverHalts c2635M c2635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2635t_closed)⟩
noncomputable def c2636M : Machine 4 := unpackMachine4 25167365557
noncomputable def c2636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c00fcc3f30f1
noncomputable def c2636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf3f3cfcce303bc0e333b033
noncomputable def c2636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2636tl c2636tr
noncomputable def c2636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2636t⟩
theorem c2636tl_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tl.values = true := by
  decide +kernel
theorem c2636tr_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636tr.values = true := by
  decide +kernel
theorem c2636t_closed : every (GhostNGram.checkLocal c2636M c2636S 1) c2636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2636tl c2636tr (by decide +kernel) c2636tl_closed c2636tr_closed
noncomputable def c2636 : VerifiedNonhalting4 := ⟨c2636M,
  GhostNGram.check_neverHalts c2636M c2636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2636t_closed)⟩
noncomputable def c2637M : Machine 4 := unpackMachine4 4687365577
noncomputable def c2637tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6418001f3027350007cc05418001f3000550007ba40000000060000055e718000007bd5e521350007cc0
noncomputable def c2637tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a920000e08aa800f99b1832003e66c613980f99a90000f38ca0550980f99a9642603e66a673980f99a9
noncomputable def c2637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2637tll c2637tlr
noncomputable def c2637trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5426001d598aa81ef563e8320001d978002d5e750e83200000e080005eaf382000a000143800280f7aaa
noncomputable def c2637trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x541803de15d906000081f01557abe07e135000081f84e6001d59a73980075660154000120e735000081f
noncomputable def c2637tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1720537085286) c2637trl c2637trr
noncomputable def c2637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656437273474) c2637tl c2637tr
noncomputable def c2637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7b9ef5bd5f579c0038000), (unpackWindows 13 3 5 0x4e7384e6c84d509c1902aa0c8315064e6a84d402a80028000), c2637t⟩
theorem c2637tll_closed : every (GhostNGram.checkLocal c2637M c2637S 2) c2637tll.values = true := by
  decide +kernel
theorem c2637tlr_closed : every (GhostNGram.checkLocal c2637M c2637S 2) c2637tlr.values = true := by
  decide +kernel
theorem c2637tl_closed : every (GhostNGram.checkLocal c2637M c2637S 2) c2637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2637tll c2637tlr (by decide +kernel) c2637tll_closed c2637tlr_closed
theorem c2637trl_closed : every (GhostNGram.checkLocal c2637M c2637S 2) c2637trl.values = true := by
  decide +kernel
theorem c2637trr_closed : every (GhostNGram.checkLocal c2637M c2637S 2) c2637trr.values = true := by
  decide +kernel
theorem c2637tr_closed : every (GhostNGram.checkLocal c2637M c2637S 2) c2637tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1720537085286) c2637trl c2637trr (by decide +kernel) c2637trl_closed c2637trr_closed
theorem c2637t_closed : every (GhostNGram.checkLocal c2637M c2637S 2) c2637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656437273474) c2637tl c2637tr (by decide +kernel) c2637tl_closed c2637tr_closed
noncomputable def c2637 : VerifiedNonhalting4 := ⟨c2637M,
  GhostNGram.check_neverHalts c2637M c2637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2637t_closed)⟩
noncomputable def c2638M : Machine 4 := unpackMachine4 5967365577
noncomputable def c2638tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812aa07aeeec32a81ebbbb083207aeeec00550007aa4000000006000004de718000007acde520c80007aa4
noncomputable def c2638tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x159bce08aa4800038264120000e095065777cc101555ddf3055955777cc166555ddf3059065777cc1
noncomputable def c2638tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63844993) c2638tll c2638tlr
noncomputable def c2638trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20c80000483cab27aed57a0cc9ebb55e0154000120d90600f5dc2000b379d43800280f59aa541803d7708aac9ebb55e
noncomputable def c2638trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x665403d61be0c80007657565403d61bd50600f584f6418000207c055566f81f2aa07acd8ff2a80007657
noncomputable def c2638tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444719626271) c2638trl c2638trr
noncomputable def c2638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c2638tl c2638tr
noncomputable def c2638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7aec07a9eb3acdf379c0038000), (unpackWindows 13 3 5 0x4199cab255660c865502aa0c831506332a565402a80028000), c2638t⟩
theorem c2638tll_closed : every (GhostNGram.checkLocal c2638M c2638S 2) c2638tll.values = true := by
  decide +kernel
theorem c2638tlr_closed : every (GhostNGram.checkLocal c2638M c2638S 2) c2638tlr.values = true := by
  decide +kernel
theorem c2638tl_closed : every (GhostNGram.checkLocal c2638M c2638S 2) c2638tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63844993) c2638tll c2638tlr (by decide +kernel) c2638tll_closed c2638tlr_closed
theorem c2638trl_closed : every (GhostNGram.checkLocal c2638M c2638S 2) c2638trl.values = true := by
  decide +kernel
theorem c2638trr_closed : every (GhostNGram.checkLocal c2638M c2638S 2) c2638trr.values = true := by
  decide +kernel
theorem c2638tr_closed : every (GhostNGram.checkLocal c2638M c2638S 2) c2638tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444719626271) c2638trl c2638trr (by decide +kernel) c2638trl_closed c2638trr_closed
theorem c2638t_closed : every (GhostNGram.checkLocal c2638M c2638S 2) c2638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c2638tl c2638tr (by decide +kernel) c2638tl_closed c2638tr_closed
noncomputable def c2638 : VerifiedNonhalting4 := ⟨c2638M,
  GhostNGram.check_neverHalts c2638M c2638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2638t_closed)⟩
noncomputable def c2639M : Machine 4 := unpackMachine4 9807365577
noncomputable def c2639tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c833f203fc43f31003c730320ccc40ffc0fff0c0fc000c00ff00cff00f31
noncomputable def c2639tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf33f3c03cf300ccc0cf30f3c33ce03f38fff203fc83ff20c0383fce
noncomputable def c2639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c2639tl c2639tr
noncomputable def c2639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2639t⟩
theorem c2639tl_closed : every (GhostNGram.checkLocal c2639M c2639S 2) c2639tl.values = true := by
  decide +kernel
theorem c2639tr_closed : every (GhostNGram.checkLocal c2639M c2639S 2) c2639tr.values = true := by
  decide +kernel
theorem c2639t_closed : every (GhostNGram.checkLocal c2639M c2639S 2) c2639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c2639tl c2639tr (by decide +kernel) c2639tl_closed c2639tr_closed
noncomputable def c2639 : VerifiedNonhalting4 := ⟨c2639M,
  GhostNGram.check_neverHalts c2639M c2639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2639t_closed)⟩
noncomputable def c2640M : Machine 4 := unpackMachine4 11087365577
noncomputable def c2640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc80ff1cc0c83332033f00ffc000c00ff0303f000f1
noncomputable def c2640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3cc0cf3333cc3cf0cf383fce0cfc80ff20c038c033
noncomputable def c2640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2640tl c2640tr
noncomputable def c2640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2640t⟩
theorem c2640tl_closed : every (GhostNGram.checkLocal c2640M c2640S 2) c2640tl.values = true := by
  decide +kernel
theorem c2640tr_closed : every (GhostNGram.checkLocal c2640M c2640S 2) c2640tr.values = true := by
  decide +kernel
theorem c2640t_closed : every (GhostNGram.checkLocal c2640M c2640S 2) c2640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2640tl c2640tr (by decide +kernel) c2640tl_closed c2640tr_closed
noncomputable def c2640 : VerifiedNonhalting4 := ⟨c2640M,
  GhostNGram.check_neverHalts c2640M c2640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2640t_closed)⟩
noncomputable def c2641M : Machine 4 := unpackMachine4 12367365577
noncomputable def c2641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc83ff20cfcb30323c3c8f3f2003c40ffc0fff0c0fc000c00ff00cff00ff1
noncomputable def c2641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf33f3c03cf0fcccc0cf30f3cc0330cccc0fce0c03833ce0ff380f33
noncomputable def c2641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c2641tl c2641tr
noncomputable def c2641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2641t⟩
theorem c2641tl_closed : every (GhostNGram.checkLocal c2641M c2641S 2) c2641tl.values = true := by
  decide +kernel
theorem c2641tr_closed : every (GhostNGram.checkLocal c2641M c2641S 2) c2641tr.values = true := by
  decide +kernel
theorem c2641t_closed : every (GhostNGram.checkLocal c2641M c2641S 2) c2641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c2641tl c2641tr (by decide +kernel) c2641tl_closed c2641tr_closed
noncomputable def c2641 : VerifiedNonhalting4 := ⟨c2641M,
  GhostNGram.check_neverHalts c2641M c2641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2641t_closed)⟩
noncomputable def c2642M : Machine 4 := unpackMachine4 17487365577
noncomputable def c2642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc83ff2cc0c833f2ccfc8cffc003c4c0fc000c00ff003ff00ff1
noncomputable def c2642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff300ccc03f303ff33ce0ff3b30ce0c03b300e0cf3b3fce
noncomputable def c2642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2642tl c2642tr
noncomputable def c2642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2642t⟩
theorem c2642tl_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642tl.values = true := by
  decide +kernel
theorem c2642tr_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642tr.values = true := by
  decide +kernel
theorem c2642t_closed : every (GhostNGram.checkLocal c2642M c2642S 2) c2642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2642tl c2642tr (by decide +kernel) c2642tl_closed c2642tr_closed
noncomputable def c2642 : VerifiedNonhalting4 := ⟨c2642M,
  GhostNGram.check_neverHalts c2642M c2642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2642t_closed)⟩
noncomputable def c2643M : Machine 4 := unpackMachine4 18767365577
noncomputable def c2643tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb379d43800280f59aa000159bce08aa480003826c520000e08002800050e0000000ca062d88007aa4b362001ea900001eb3794000000006000004de71800154001ea900003ce3281
noncomputable def c2643tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22db00076d7b36c001db5d51680f58cf015559be27caa89eb36bf8b62001db5ecd880004836c5a000227c05500004836c5a03d6d19b6680f5b468b62000120db66800089f
noncomputable def c2643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1449149815622) c2643tl c2643tr
noncomputable def c2643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7a9eb3acdf379c0038000), (unpackWindows 11 3 5 0x166da2db59b18b625545b66b62d545a02a80028000), c2643t⟩
theorem c2643tl_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643tl.values = true := by
  decide +kernel
theorem c2643tr_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643tr.values = true := by
  decide +kernel
theorem c2643t_closed : every (GhostNGram.checkLocal c2643M c2643S 2) c2643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1449149815622) c2643tl c2643tr (by decide +kernel) c2643tl_closed c2643tr_closed
noncomputable def c2643 : VerifiedNonhalting4 := ⟨c2643M,
  GhostNGram.check_neverHalts c2643M c2643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2643t_closed)⟩
noncomputable def c2644M : Machine 4 := unpackMachine4 22607365577
noncomputable def c2644tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c4fffcffff000f1f03f00ffc000c00ff0303f03ffc
noncomputable def c2644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcb30320cfc8f3f20ffc4fff13cfc7f3f103fc7fff1
noncomputable def c2644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c2644tll c2644tlr
noncomputable def c2644trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcefff3bf3ce03f383fcefc33833ce0c03bf00e3c338f3ce
noncomputable def c2644trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffff03fc03fff00cfc03f303fcc3ff
noncomputable def c2644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2644trl c2644trr
noncomputable def c2644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2644tl c2644tr
noncomputable def c2644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2644t⟩
theorem c2644tll_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tll.values = true := by
  decide +kernel
theorem c2644tlr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tlr.values = true := by
  decide +kernel
theorem c2644tl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c2644tll c2644tlr (by decide +kernel) c2644tll_closed c2644tlr_closed
theorem c2644trl_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trl.values = true := by
  decide +kernel
theorem c2644trr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644trr.values = true := by
  decide +kernel
theorem c2644tr_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2644trl c2644trr (by decide +kernel) c2644trl_closed c2644trr_closed
theorem c2644t_closed : every (GhostNGram.checkLocal c2644M c2644S 2) c2644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2644tl c2644tr (by decide +kernel) c2644tl_closed c2644tr_closed
noncomputable def c2644 : VerifiedNonhalting4 := ⟨c2644M,
  GhostNGram.check_neverHalts c2644M c2644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2644t_closed)⟩
noncomputable def c2645M : Machine 4 := unpackMachine4 23887365577
noncomputable def c2645tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc80ff1cc0c80ffc000c00ff0303f000f1
noncomputable def c2645tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff30ffc3fce0ffc8300e0cf38c033
noncomputable def c2645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2645tl c2645tr
noncomputable def c2645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2645t⟩
theorem c2645tl_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tl.values = true := by
  decide +kernel
theorem c2645tr_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645tr.values = true := by
  decide +kernel
theorem c2645t_closed : every (GhostNGram.checkLocal c2645M c2645S 2) c2645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2645tl c2645tr (by decide +kernel) c2645tl_closed c2645tr_closed
noncomputable def c2645 : VerifiedNonhalting4 := ⟨c2645M,
  GhostNGram.check_neverHalts c2645M c2645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2645t_closed)⟩
noncomputable def c2646M : Machine 4 := unpackMachine4 25167365577
noncomputable def c2646tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1cc0c8fffcffff000f1f03f00ffc000c00ff0303f03ffc
noncomputable def c2646tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3ce03f3bf0ce0cf38f3ce0c03bf00e3cfcbf3f203fc8f0ce
noncomputable def c2646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2646tll c2646tlr
noncomputable def c2646trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc33f33cfcff3f3f00ccf0f33ff3bffce300cff0f3
noncomputable def c2646trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffff03fc03fffffcfc03f303fcc3ff
noncomputable def c2646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65523) c2646trl c2646trr
noncomputable def c2646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c2646tl c2646tr
noncomputable def c2646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2646t⟩
theorem c2646tll_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646tll.values = true := by
  decide +kernel
theorem c2646tlr_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646tlr.values = true := by
  decide +kernel
theorem c2646tl_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2646tll c2646tlr (by decide +kernel) c2646tll_closed c2646tlr_closed
theorem c2646trl_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646trl.values = true := by
  decide +kernel
theorem c2646trr_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646trr.values = true := by
  decide +kernel
theorem c2646tr_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65523) c2646trl c2646trr (by decide +kernel) c2646trl_closed c2646trr_closed
theorem c2646t_closed : every (GhostNGram.checkLocal c2646M c2646S 2) c2646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c2646tl c2646tr (by decide +kernel) c2646tl_closed c2646tr_closed
noncomputable def c2646 : VerifiedNonhalting4 := ⟨c2646M,
  GhostNGram.check_neverHalts c2646M c2646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2646t_closed)⟩
noncomputable def c2647M : Machine 4 := unpackMachine4 3407365597
noncomputable def c2647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cff3ffcc3f3f33b033cfccc0ec3c4c3200c403003f30fc03c4cce
noncomputable def c2647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2647t⟩
theorem c2647t_closed : every (GhostNGram.checkLocal c2647M c2647S 1) c2647t.values = true := by
  decide +kernel
noncomputable def c2647 : VerifiedNonhalting4 := ⟨c2647M,
  GhostNGram.check_neverHalts c2647M c2647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2647t_closed)⟩
noncomputable def c2648M : Machine 4 := unpackMachine4 4687365597
noncomputable def c2648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f103f30fc00c00f0c3c00f1
noncomputable def c2648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f3f33fcfff3f33b03330c8c0e33383f3
noncomputable def c2648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2648tl c2648tr
noncomputable def c2648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2648t⟩
theorem c2648tl_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tl.values = true := by
  decide +kernel
theorem c2648tr_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648tr.values = true := by
  decide +kernel
theorem c2648t_closed : every (GhostNGram.checkLocal c2648M c2648S 1) c2648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2648tl c2648tr (by decide +kernel) c2648tl_closed c2648tr_closed
noncomputable def c2648 : VerifiedNonhalting4 := ⟨c2648M,
  GhostNGram.check_neverHalts c2648M c2648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2648t_closed)⟩
noncomputable def c2649M : Machine 4 := unpackMachine4 11087365597
noncomputable def c2649tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032cc0c800f130ff0cffc00fc430fc333f000fc000c00cf0303f03cfc
noncomputable def c2649tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff20c03b3cf23fccb30f2ccfc8f33203cc8fc320f0cb3c32ccccb3f32
noncomputable def c2649tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2649tll c2649tlr
noncomputable def c2649trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30ffcccf33330ccc33300fccf3ce3ff383cce0c338f0ce3f338c033
noncomputable def c2649trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f3fcfcff033fcccf00f3fc30f33c3fcc0ff003ccc0f30c3fcf0f
noncomputable def c2649tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c2649trl c2649trr
noncomputable def c2649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c2649tl c2649tr
noncomputable def c2649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c2649t⟩
theorem c2649tll_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tll.values = true := by
  decide +kernel
theorem c2649tlr_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tlr.values = true := by
  decide +kernel
theorem c2649tl_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2649tll c2649tlr (by decide +kernel) c2649tll_closed c2649tlr_closed
theorem c2649trl_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649trl.values = true := by
  decide +kernel
theorem c2649trr_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649trr.values = true := by
  decide +kernel
theorem c2649tr_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c2649trl c2649trr (by decide +kernel) c2649trl_closed c2649trr_closed
theorem c2649t_closed : every (GhostNGram.checkLocal c2649M c2649S 2) c2649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c2649tl c2649tr (by decide +kernel) c2649tl_closed c2649tr_closed
noncomputable def c2649 : VerifiedNonhalting4 := ⟨c2649M,
  GhostNGram.check_neverHalts c2649M c2649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2649t_closed)⟩
noncomputable def c2650M : Machine 4 := unpackMachine4 22607365597
noncomputable def c2650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e33c7cf130c80f100c00fcc3f30f1
noncomputable def c2650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcff3ffcc3f3333bccec0cf3f3
noncomputable def c2650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2650tl c2650tr
noncomputable def c2650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2650t⟩
theorem c2650tl_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tl.values = true := by
  decide +kernel
theorem c2650tr_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650tr.values = true := by
  decide +kernel
theorem c2650t_closed : every (GhostNGram.checkLocal c2650M c2650S 1) c2650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2650tl c2650tr (by decide +kernel) c2650tl_closed c2650tr_closed
noncomputable def c2650 : VerifiedNonhalting4 := ⟨c2650M,
  GhostNGram.check_neverHalts c2650M c2650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2650t_closed)⟩
noncomputable def c2651M : Machine 4 := unpackMachine4 23887365597
noncomputable def c2651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc83ff2cc0c8f0f20cfc80ffc003c4c0fc000c00ff00cff00ff1
noncomputable def c2651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33fffc03f303fcc3ff300cc33f33c33833ce0ff380ff3
noncomputable def c2651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2651tl c2651tr
noncomputable def c2651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2651t⟩
theorem c2651tl_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tl.values = true := by
  decide +kernel
theorem c2651tr_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651tr.values = true := by
  decide +kernel
theorem c2651t_closed : every (GhostNGram.checkLocal c2651M c2651S 2) c2651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2651tl c2651tr (by decide +kernel) c2651tl_closed c2651tr_closed
noncomputable def c2651 : VerifiedNonhalting4 := ⟨c2651M,
  GhostNGram.check_neverHalts c2651M c2651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2651t_closed)⟩
noncomputable def c2652M : Machine 4 := unpackMachine4 847573217
noncomputable def c2652tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33340cf1303373330000c003300ccc000f1
noncomputable def c2652tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc033303cc330ecc0c8300ecc03b330e
noncomputable def c2652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2652tl c2652tr
noncomputable def c2652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2652t⟩
theorem c2652tl_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tl.values = true := by
  decide +kernel
theorem c2652tr_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652tr.values = true := by
  decide +kernel
theorem c2652t_closed : every (GhostNGram.checkLocal c2652M c2652S 2) c2652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2652tl c2652tr (by decide +kernel) c2652tl_closed c2652tr_closed
noncomputable def c2652 : VerifiedNonhalting4 := ⟨c2652M,
  GhostNGram.check_neverHalts c2652M c2652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2652t_closed)⟩
noncomputable def c2653M : Machine 4 := unpackMachine4 847589217
noncomputable def c2653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc8cccdcc0c8c0cd000c000f1033c40ccd
noncomputable def c2653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc033303cc330ecccc8300ecc03b330e
noncomputable def c2653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2653tl c2653tr
noncomputable def c2653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2653t⟩
theorem c2653tl_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tl.values = true := by
  decide +kernel
theorem c2653tr_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653tr.values = true := by
  decide +kernel
theorem c2653t_closed : every (GhostNGram.checkLocal c2653M c2653S 2) c2653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2653tl c2653tr (by decide +kernel) c2653tl_closed c2653tr_closed
noncomputable def c2653 : VerifiedNonhalting4 := ⟨c2653M,
  GhostNGram.check_neverHalts c2653M c2653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2653t_closed)⟩
noncomputable def c2654M : Machine 4 := unpackMachine4 8527597217
noncomputable def c2654tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc8f0f20ff373032cf0c8cccd0cf3400f1000c00c3030334cfcd
noncomputable def c2654tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f330cc333333ccc300e0f03b3ff2ccfc8f3f23ffc8c033
noncomputable def c2654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2654tl c2654tr
noncomputable def c2654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2654t⟩
theorem c2654tl_closed : every (GhostNGram.checkLocal c2654M c2654S 2) c2654tl.values = true := by
  decide +kernel
theorem c2654tr_closed : every (GhostNGram.checkLocal c2654M c2654S 2) c2654tr.values = true := by
  decide +kernel
theorem c2654t_closed : every (GhostNGram.checkLocal c2654M c2654S 2) c2654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2654tl c2654tr (by decide +kernel) c2654tl_closed c2654tr_closed
noncomputable def c2654 : VerifiedNonhalting4 := ⟨c2654M,
  GhostNGram.check_neverHalts c2654M c2654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2654t_closed)⟩
noncomputable def c2655M : Machine 4 := unpackMachine4 21327597217
noncomputable def c2655tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c8f0f200f3433cd03f3400f100fc40cf0000c030f00f3c0c0cd
noncomputable def c2655tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33cfc333303cccc03f0c3383cce0cfc83ff20c038c033
noncomputable def c2655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2655tl c2655tr
noncomputable def c2655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2655t⟩
theorem c2655tl_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tl.values = true := by
  decide +kernel
theorem c2655tr_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655tr.values = true := by
  decide +kernel
theorem c2655t_closed : every (GhostNGram.checkLocal c2655M c2655S 2) c2655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2655tl c2655tr (by decide +kernel) c2655tl_closed c2655tr_closed
noncomputable def c2655 : VerifiedNonhalting4 := ⟨c2655M,
  GhostNGram.check_neverHalts c2655M c2655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2655t_closed)⟩
noncomputable def c2656M : Machine 4 := unpackMachine4 3407653217
noncomputable def c2656tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x33960015ec8cb240000a04b9600f1ec8ce5803c7b20b960015ec801587dafb20b9600efec8000000006000006eef180000a03eeec339600efec8
noncomputable def c2656tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5c9e3dcb12e7278f72c405c9dfdcb12e7277f72c739c9dfdcb1cb240002a740560007da50001778ca072c9000779500007ddde54002ed7dcb1
noncomputable def c2656tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2656tll c2656tlr
noncomputable def c2656trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5c9f6b6762e7203bd9d8ac48000382000a0001838002eeef60e2b2403ed7772c900078ed01720af72c4b9c82bdcb1ce720af72c59228000382
noncomputable def c2656trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce58000255f396000793f01587dde4ff3960007947ce7200559d805600004832e7203c59db39c80f16762e7200559d8b9600fb92f
noncomputable def c2656tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546704442998) c2656trl c2656trr
noncomputable def c2656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546735172785) c2656tl c2656tr
noncomputable def c2656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xfb3eee0054078eeef01de7dac0038000), (unpackWindows 9 3 5 0x67392e7202e72c9672c2e5802b00028000), c2656t⟩
theorem c2656tll_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656tll.values = true := by
  decide +kernel
theorem c2656tlr_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656tlr.values = true := by
  decide +kernel
theorem c2656tl_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2656tll c2656tlr (by decide +kernel) c2656tll_closed c2656tlr_closed
theorem c2656trl_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656trl.values = true := by
  decide +kernel
theorem c2656trr_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656trr.values = true := by
  decide +kernel
theorem c2656tr_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546704442998) c2656trl c2656trr (by decide +kernel) c2656trl_closed c2656trr_closed
theorem c2656t_closed : every (GhostNGram.checkLocal c2656M c2656S 2) c2656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546735172785) c2656tl c2656tr (by decide +kernel) c2656tl_closed c2656tr_closed
noncomputable def c2656 : VerifiedNonhalting4 := ⟨c2656M,
  GhostNGram.check_neverHalts c2656M c2656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2656t_closed)⟩
noncomputable def c2657M : Machine 4 := unpackMachine4 4687653217
noncomputable def c2657tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x53947aceee55751eb3bb953a0001ea940001eb36950154001ea940551eb3bb90000000ca05ca700f59c0ba9c03d670000280f59a800000000600000566d1802a9c03d67000004da3281
noncomputable def c2657tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5394001dd5d575000775753a0000120eeab80f554e0154000120c0551eb37372aae03d553aea7000081e2a9c03d5538002d66d50e74120000e08002800050e729c0002079cab80f554e
noncomputable def c2657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731352400770) c2657tl c2657tr
noncomputable def c2657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf53d6759b40038000), (unpackWindows 12 3 5 0xbaaee55caaba9d0ba9ce538aa72aea539402a80028000), c2657t⟩
theorem c2657tl_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657tl.values = true := by
  decide +kernel
theorem c2657tr_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657tr.values = true := by
  decide +kernel
theorem c2657t_closed : every (GhostNGram.checkLocal c2657M c2657S 2) c2657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731352400770) c2657tl c2657tr (by decide +kernel) c2657tl_closed c2657tr_closed
noncomputable def c2657 : VerifiedNonhalting4 := ⟨c2657M,
  GhostNGram.check_neverHalts c2657M c2657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2657t_closed)⟩
noncomputable def c2658M : Machine 4 := unpackMachine4 5967653217
noncomputable def c2658tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x54187be77055b51ef9dc166d47be77059090007ba50154001ee955090007ba501547be770400055e3281832003df32000000032812aa003df320000000018000017abc60000280f7aa8daa003df3200001ef5795
noncomputable def c2658tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5418001e17d5b5000785f66d4001e17c0551ef583fdaa0000247e0c8000091f2aa003dd95d5090000483833603dd59805500004832ab603dd59a1248000382000a0001438002deaf50edab603dd5999090000483
noncomputable def c2658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731352400770) c2658tl c2658tr
noncomputable def c2658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73deb7abc0038000), (unpackWindows 14 3 5 0x20cded5b2ab6c8495094190daa05541506336a56d402a80028000), c2658t⟩
theorem c2658tl_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tl.values = true := by
  decide +kernel
theorem c2658tr_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658tr.values = true := by
  decide +kernel
theorem c2658t_closed : every (GhostNGram.checkLocal c2658M c2658S 2) c2658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731352400770) c2658tl c2658tr (by decide +kernel) c2658tl_closed c2658tr_closed
noncomputable def c2658 : VerifiedNonhalting4 := ⟨c2658M,
  GhostNGram.check_neverHalts c2658M c2658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2658t_closed)⟩
noncomputable def c2659M : Machine 4 := unpackMachine4 8527653217
noncomputable def c2659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f400f103fc4c0fd00fc033f0000c033300fcc00ff0
noncomputable def c2659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3033ccccf30f3c3fcecc0c8300e0cf38c033
noncomputable def c2659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2659tl c2659tr
noncomputable def c2659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2659t⟩
theorem c2659tl_closed : every (GhostNGram.checkLocal c2659M c2659S 2) c2659tl.values = true := by
  decide +kernel
theorem c2659tr_closed : every (GhostNGram.checkLocal c2659M c2659S 2) c2659tr.values = true := by
  decide +kernel
theorem c2659t_closed : every (GhostNGram.checkLocal c2659M c2659S 2) c2659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2659tl c2659tr (by decide +kernel) c2659tl_closed c2659tr_closed
noncomputable def c2659 : VerifiedNonhalting4 := ⟨c2659M,
  GhostNGram.check_neverHalts c2659M c2659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2659t_closed)⟩
noncomputable def c2660M : Machine 4 := unpackMachine4 11087653217
noncomputable def c2660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c8c0fd033f40ffd03fc000f1000c003f00cfc00ff1
noncomputable def c2660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3033ccccf30f3c3fce0fcc8300e0cf38c033
noncomputable def c2660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2660tl c2660tr
noncomputable def c2660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2660t⟩
theorem c2660tl_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660tl.values = true := by
  decide +kernel
theorem c2660tr_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660tr.values = true := by
  decide +kernel
theorem c2660t_closed : every (GhostNGram.checkLocal c2660M c2660S 2) c2660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2660tl c2660tr (by decide +kernel) c2660tl_closed c2660tr_closed
noncomputable def c2660 : VerifiedNonhalting4 := ⟨c2660M,
  GhostNGram.check_neverHalts c2660M c2660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2660t_closed)⟩
noncomputable def c2661M : Machine 4 := unpackMachine4 17487653217
noncomputable def c2661tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff7303203fc4c0fd03ff43ff0cffc333f0000c033f003fc000f1
noncomputable def c2661tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffcc033300fcc0ffccf383fcecc03b30ce0cf3b3fce
noncomputable def c2661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2661tl c2661tr
noncomputable def c2661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2661t⟩
theorem c2661tl_closed : every (GhostNGram.checkLocal c2661M c2661S 2) c2661tl.values = true := by
  decide +kernel
theorem c2661tr_closed : every (GhostNGram.checkLocal c2661M c2661S 2) c2661tr.values = true := by
  decide +kernel
theorem c2661t_closed : every (GhostNGram.checkLocal c2661M c2661S 2) c2661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2661tl c2661tr (by decide +kernel) c2661tl_closed c2661tr_closed
noncomputable def c2661 : VerifiedNonhalting4 := ⟨c2661M,
  GhostNGram.check_neverHalts c2661M c2661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2661t_closed)⟩
noncomputable def c2662M : Machine 4 := unpackMachine4 21327653217
noncomputable def c2662t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc0ff30ffc3fce0c03833ce300cc0ffd03fc4c0fd0ffc000300cfc00ff0003c73032
noncomputable def c2662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2662t⟩
theorem c2662t_closed : every (GhostNGram.checkLocal c2662M c2662S 2) c2662t.values = true := by
  decide +kernel
noncomputable def c2662 : VerifiedNonhalting4 := ⟨c2662M,
  GhostNGram.check_neverHalts c2662M c2662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2662t_closed)⟩
noncomputable def c2663M : Machine 4 := unpackMachine4 23887653217
noncomputable def c2663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c8c0fd03ff400f1000c033f003fc00ff1
noncomputable def c2663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff30ffc3fce0ffc8300e0cf38c033
noncomputable def c2663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2663tl c2663tr
noncomputable def c2663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2663t⟩
theorem c2663tl_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663tl.values = true := by
  decide +kernel
theorem c2663tr_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663tr.values = true := by
  decide +kernel
theorem c2663t_closed : every (GhostNGram.checkLocal c2663M c2663S 2) c2663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2663tl c2663tr (by decide +kernel) c2663tl_closed c2663tr_closed
noncomputable def c2663 : VerifiedNonhalting4 := ⟨c2663M,
  GhostNGram.check_neverHalts c2663M c2663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2663t_closed)⟩
noncomputable def c2664M : Machine 4 := unpackMachine4 2127661217
noncomputable def c2664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff33b033303b0fd30c8cceffc73f13fc70f100c00f10fc40fd
noncomputable def c2664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2664t⟩
theorem c2664t_closed : every (GhostNGram.checkLocal c2664M c2664S 1) c2664t.values = true := by
  decide +kernel
noncomputable def c2664 : VerifiedNonhalting4 := ⟨c2664M,
  GhostNGram.check_neverHalts c2664M c2664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2664t_closed)⟩
noncomputable def c2665M : Machine 4 := unpackMachine4 14927661217
noncomputable def c2665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffccec0ccc0ec3f4c32333bff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c2665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2665t⟩
theorem c2665t_closed : every (GhostNGram.checkLocal c2665M c2665S 1) c2665t.values = true := by
  decide +kernel
noncomputable def c2665 : VerifiedNonhalting4 := ⟨c2665M,
  GhostNGram.check_neverHalts c2665M c2665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2665t_closed)⟩
noncomputable def c2666M : Machine 4 := unpackMachine4 2127677217
noncomputable def c2666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f3fcfff30fcfccec0cf3f3303b0fd30cb0f100c00f103f4cce
noncomputable def c2666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2666t⟩
theorem c2666t_closed : every (GhostNGram.checkLocal c2666M c2666S 1) c2666t.values = true := by
  decide +kernel
noncomputable def c2666 : VerifiedNonhalting4 := ⟨c2666M,
  GhostNGram.check_neverHalts c2666M c2666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2666t_closed)⟩
noncomputable def c2667M : Machine 4 := unpackMachine4 8527677217
noncomputable def c2667tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc0fc300ccc333303c0c03c30000c03030cc0c33c30
noncomputable def c2667tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fd003f4c0fd0c3f400f10fcc33f303fcc00cf1
noncomputable def c2667tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c2667tlll c2667tllr
noncomputable def c2667tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cb3c32ccccb3f3230ff4cffd333f43cfdcf3f73032
noncomputable def c2667tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ecf038330eccc3b300eccfcb3ff20c0383c0e
noncomputable def c2667tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c2667tlrl c2667tlrr
noncomputable def c2667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2667tll c2667tlr
noncomputable def c2667trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3b33ce3cf3b3fce0f33b3cce0c33b30ce3c338fcce
noncomputable def c2667trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f300fccc3f30cfccc0f3330ccc33333cccccf3
noncomputable def c2667trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2667trll c2667trlr
noncomputable def c2667trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0ff303cc30ff0c3fc00f0ffcf3ff33003ccc0f
noncomputable def c2667trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcf30f3fc3cf33f3fcccf3033fc0cf3333c03cf
noncomputable def c2667trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249615) c2667trrl c2667trrr
noncomputable def c2667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c2667trl c2667trr
noncomputable def c2667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c2667tl c2667tr
noncomputable def c2667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c2667t⟩
theorem c2667tlll_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tlll.values = true := by
  decide +kernel
theorem c2667tllr_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tllr.values = true := by
  decide +kernel
theorem c2667tll_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c2667tlll c2667tllr (by decide +kernel) c2667tlll_closed c2667tllr_closed
theorem c2667tlrl_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tlrl.values = true := by
  decide +kernel
theorem c2667tlrr_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tlrr.values = true := by
  decide +kernel
theorem c2667tlr_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c2667tlrl c2667tlrr (by decide +kernel) c2667tlrl_closed c2667tlrr_closed
theorem c2667tl_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2667tll c2667tlr (by decide +kernel) c2667tll_closed c2667tlr_closed
theorem c2667trll_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667trll.values = true := by
  decide +kernel
theorem c2667trlr_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667trlr.values = true := by
  decide +kernel
theorem c2667trl_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2667trll c2667trlr (by decide +kernel) c2667trll_closed c2667trlr_closed
theorem c2667trrl_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667trrl.values = true := by
  decide +kernel
theorem c2667trrr_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667trrr.values = true := by
  decide +kernel
theorem c2667trr_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249615) c2667trrl c2667trrr (by decide +kernel) c2667trrl_closed c2667trrr_closed
theorem c2667tr_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c2667trl c2667trr (by decide +kernel) c2667trl_closed c2667trr_closed
theorem c2667t_closed : every (GhostNGram.checkLocal c2667M c2667S 2) c2667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c2667tl c2667tr (by decide +kernel) c2667tl_closed c2667tr_closed
noncomputable def c2667 : VerifiedNonhalting4 := ⟨c2667M,
  GhostNGram.check_neverHalts c2667M c2667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2667t_closed)⟩
noncomputable def c2668M : Machine 4 := unpackMachine4 14927677217
noncomputable def c2668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcff3ffcc3f3f33b033cfccc0ec3f4c32c3c403030c00f103f4cce
noncomputable def c2668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2668t⟩
theorem c2668t_closed : every (GhostNGram.checkLocal c2668M c2668S 1) c2668t.values = true := by
  decide +kernel
noncomputable def c2668 : VerifiedNonhalting4 := ⟨c2668M,
  GhostNGram.check_neverHalts c2668M c2668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2668t_closed)⟩
noncomputable def c2669M : Machine 4 := unpackMachine4 21327677217
noncomputable def c2669tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffdcc0c80ff1303f433fd03fc03ff0000c0f0f00cfc000f1
noncomputable def c2669tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33fffc03f303fcc3ff300cc33f33c33833ce0ff380ff3
noncomputable def c2669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2669tl c2669tr
noncomputable def c2669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2669t⟩
theorem c2669tl_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tl.values = true := by
  decide +kernel
theorem c2669tr_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669tr.values = true := by
  decide +kernel
theorem c2669t_closed : every (GhostNGram.checkLocal c2669M c2669S 2) c2669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2669tl c2669tr (by decide +kernel) c2669tl_closed c2669tr_closed
noncomputable def c2669 : VerifiedNonhalting4 := ⟨c2669M,
  GhostNGram.check_neverHalts c2669M c2669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2669t_closed)⟩
noncomputable def c2670M : Machine 4 := unpackMachine4 8527685217
noncomputable def c2670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033003c0ce303bc0ec338cf1f3c40f100c3030c3c4c32
noncomputable def c2670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2670t⟩
theorem c2670t_closed : every (GhostNGram.checkLocal c2670M c2670S 1) c2670t.values = true := by
  decide +kernel
noncomputable def c2670 : VerifiedNonhalting4 := ⟨c2670M,
  GhostNGram.check_neverHalts c2670M c2670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2670t_closed)⟩
noncomputable def c2671M : Machine 4 := unpackMachine4 14927733217
noncomputable def c2671tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf10f3c73cf1333c40cf1c33c7ccf1003c4c330f0cc00330000c03030c0cc300f1
noncomputable def c2671tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003f303cfc0f3f033bf30e30338c033ccc3b300e0cc3b30320033700cd0c038f30e
noncomputable def c2671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2671tl c2671tr
noncomputable def c2671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2671t⟩
theorem c2671tl_closed : every (GhostNGram.checkLocal c2671M c2671S 2) c2671tl.values = true := by
  decide +kernel
theorem c2671tr_closed : every (GhostNGram.checkLocal c2671M c2671S 2) c2671tr.values = true := by
  decide +kernel
theorem c2671t_closed : every (GhostNGram.checkLocal c2671M c2671S 2) c2671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2671tl c2671tr (by decide +kernel) c2671tl_closed c2671tr_closed
noncomputable def c2671 : VerifiedNonhalting4 := ⟨c2671M,
  GhostNGram.check_neverHalts c2671M c2671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2671t_closed)⟩
noncomputable def c2672M : Machine 4 := unpackMachine4 14927821217
noncomputable def c2672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c2672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33b03300ff0ce30c8c0e0338cce
noncomputable def c2672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2672tl c2672tr
noncomputable def c2672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2672t⟩
theorem c2672tl_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tl.values = true := by
  decide +kernel
theorem c2672tr_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672tr.values = true := by
  decide +kernel
theorem c2672t_closed : every (GhostNGram.checkLocal c2672M c2672S 1) c2672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2672tl c2672tr (by decide +kernel) c2672tl_closed c2672tr_closed
noncomputable def c2672 : VerifiedNonhalting4 := ⟨c2672M,
  GhostNGram.check_neverHalts c2672M c2672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2672t_closed)⟩
noncomputable def c2673M : Machine 4 := unpackMachine4 14927837217
noncomputable def c2673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec3f4c32303b0f100c0c3003c40fd
noncomputable def c2673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3fcfff300fc3f3333bccec0cf3f3
noncomputable def c2673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2673tl c2673tr
noncomputable def c2673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2673t⟩
theorem c2673tl_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tl.values = true := by
  decide +kernel
theorem c2673tr_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673tr.values = true := by
  decide +kernel
theorem c2673t_closed : every (GhostNGram.checkLocal c2673M c2673S 1) c2673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2673tl c2673tr (by decide +kernel) c2673tl_closed c2673tr_closed
noncomputable def c2673 : VerifiedNonhalting4 := ⟨c2673M,
  GhostNGram.check_neverHalts c2673M c2673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2673t_closed)⟩
noncomputable def c2674M : Machine 4 := unpackMachine4 21327757217
noncomputable def c2674tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc0fcf00cfc00ff03c3c00cf0000c0c0f00c3c03cf0
noncomputable def c2674tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03b30320cfc83ff200f3433cd00fc433f103fc40fcd
noncomputable def c2674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2674tll c2674tlr
noncomputable def c2674trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00fc3fce300cc0f333f33833ce0c338f0ce0f3380fce
noncomputable def c2674trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc03ff30ffc0ffff3cfcc0fff00fc0f3f33cfcccff
noncomputable def c2674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c2674trl c2674trr
noncomputable def c2674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c2674tl c2674tr
noncomputable def c2674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c2674t⟩
theorem c2674tll_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674tll.values = true := by
  decide +kernel
theorem c2674tlr_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674tlr.values = true := by
  decide +kernel
theorem c2674tl_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2674tll c2674tlr (by decide +kernel) c2674tll_closed c2674tlr_closed
theorem c2674trl_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674trl.values = true := by
  decide +kernel
theorem c2674trr_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674trr.values = true := by
  decide +kernel
theorem c2674tr_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c2674trl c2674trr (by decide +kernel) c2674trl_closed c2674trr_closed
theorem c2674t_closed : every (GhostNGram.checkLocal c2674M c2674S 2) c2674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c2674tl c2674tr (by decide +kernel) c2674tl_closed c2674tr_closed
noncomputable def c2674 : VerifiedNonhalting4 := ⟨c2674M,
  GhostNGram.check_neverHalts c2674M c2674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2674t_closed)⟩
noncomputable def c2675M : Machine 4 := unpackMachine4 21327837217
noncomputable def c2675tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff730320cfc40ff10cff40ff00ffc0f0f0000c0c0f00cfc000f1
noncomputable def c2675tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccffff00fcc0ff30ffcc03303fcc33ce30338f0ce0ff3b003f
noncomputable def c2675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2675tl c2675tr
noncomputable def c2675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2675t⟩
theorem c2675tl_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675tl.values = true := by
  decide +kernel
theorem c2675tr_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675tr.values = true := by
  decide +kernel
theorem c2675t_closed : every (GhostNGram.checkLocal c2675M c2675S 2) c2675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2675tl c2675tr (by decide +kernel) c2675tl_closed c2675tr_closed
noncomputable def c2675 : VerifiedNonhalting4 := ⟨c2675M,
  GhostNGram.check_neverHalts c2675M c2675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2675t_closed)⟩
noncomputable def c2676M : Machine 4 := unpackMachine4 2127845337
noncomputable def c2676t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fc0e30c8c0ec0cf0f133c400c00c303003c7cf1
noncomputable def c2676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2676t⟩
theorem c2676t_closed : every (GhostNGram.checkLocal c2676M c2676S 1) c2676t.values = true := by
  decide +kernel
noncomputable def c2676 : VerifiedNonhalting4 := ⟨c2676M,
  GhostNGram.check_neverHalts c2676M c2676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2676t_closed)⟩
noncomputable def c2677M : Machine 4 := unpackMachine4 2127845537
noncomputable def c2677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc403c00c00f0c3c00f1
noncomputable def c2677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033fcce30c8c0e333b033
noncomputable def c2677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2677tl c2677tr
noncomputable def c2677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2677t⟩
theorem c2677tl_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tl.values = true := by
  decide +kernel
theorem c2677tr_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677tr.values = true := by
  decide +kernel
theorem c2677t_closed : every (GhostNGram.checkLocal c2677M c2677S 1) c2677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2677tl c2677tr (by decide +kernel) c2677tl_closed c2677tr_closed
noncomputable def c2677 : VerifiedNonhalting4 := ⟨c2677M,
  GhostNGram.check_neverHalts c2677M c2677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2677t_closed)⟩
noncomputable def c2678M : Machine 4 := unpackMachine4 3407893217
noncomputable def c2678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33fc0e30c8c0ec0cccf1f3c40f100c3030c3c400d
noncomputable def c2678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2678t⟩
theorem c2678t_closed : every (GhostNGram.checkLocal c2678M c2678S 1) c2678t.values = true := by
  decide +kernel
noncomputable def c2678 : VerifiedNonhalting4 := ⟨c2678M,
  GhostNGram.check_neverHalts c2678M c2678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2678t_closed)⟩
noncomputable def c2679M : Machine 4 := unpackMachine4 3407973217
noncomputable def c2679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc403100c00f0c3c00f1
noncomputable def c2679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cf00f033ccce00f4c32303bcce
noncomputable def c2679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2679tl c2679tr
noncomputable def c2679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2679t⟩
theorem c2679tl_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tl.values = true := by
  decide +kernel
theorem c2679tr_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679tr.values = true := by
  decide +kernel
theorem c2679t_closed : every (GhostNGram.checkLocal c2679M c2679S 1) c2679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2679tl c2679tr (by decide +kernel) c2679tl_closed c2679tr_closed
noncomputable def c2679 : VerifiedNonhalting4 := ⟨c2679M,
  GhostNGram.check_neverHalts c2679M c2679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2679t_closed)⟩
noncomputable def c2680M : Machine 4 := unpackMachine4 8527861217
noncomputable def c2680tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3000c43310cc333000c0c30f0c0f30
noncomputable def c2680tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333730d03370cd003700d33c7cf10fc430d
noncomputable def c2680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2680tll c2680tlr
noncomputable def c2680trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f38f0efc38cce3fc8c0e30c8f3233cbc0e
noncomputable def c2680trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f00fcccf0f3cfcf30f
noncomputable def c2680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2680trl c2680trr
noncomputable def c2680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2680tl c2680tr
noncomputable def c2680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2680t⟩
theorem c2680tll_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tll.values = true := by
  decide +kernel
theorem c2680tlr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tlr.values = true := by
  decide +kernel
theorem c2680tl_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2680tll c2680tlr (by decide +kernel) c2680tll_closed c2680tlr_closed
theorem c2680trl_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680trl.values = true := by
  decide +kernel
theorem c2680trr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680trr.values = true := by
  decide +kernel
theorem c2680tr_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2680trl c2680trr (by decide +kernel) c2680trl_closed c2680trr_closed
theorem c2680t_closed : every (GhostNGram.checkLocal c2680M c2680S 1) c2680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2680tl c2680tr (by decide +kernel) c2680tl_closed c2680tr_closed
noncomputable def c2680 : VerifiedNonhalting4 := ⟨c2680M,
  GhostNGram.check_neverHalts c2680M c2680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2680t_closed)⟩
noncomputable def c2681M : Machine 4 := unpackMachine4 8527869217
noncomputable def c2681tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7f3003c70f10cc333000c0c30f0c0f30
noncomputable def c2681tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038cf23fc800ef334c3203370cd3334f32
noncomputable def c2681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2681tll c2681tlr
noncomputable def c2681trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccfce00cf0333c3bf0ef03830ecc38cce
noncomputable def c2681trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcfcf00f03cf0f30fcf30f
noncomputable def c2681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2681trl c2681trr
noncomputable def c2681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2681tl c2681tr
noncomputable def c2681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2681t⟩
theorem c2681tll_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tll.values = true := by
  decide +kernel
theorem c2681tlr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tlr.values = true := by
  decide +kernel
theorem c2681tl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2681tll c2681tlr (by decide +kernel) c2681tll_closed c2681tlr_closed
theorem c2681trl_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681trl.values = true := by
  decide +kernel
theorem c2681trr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681trr.values = true := by
  decide +kernel
theorem c2681tr_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2681trl c2681trr (by decide +kernel) c2681trl_closed c2681trr_closed
theorem c2681t_closed : every (GhostNGram.checkLocal c2681M c2681S 1) c2681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2681tl c2681tr (by decide +kernel) c2681tl_closed c2681tr_closed
noncomputable def c2681 : VerifiedNonhalting4 := ⟨c2681M,
  GhostNGram.check_neverHalts c2681M c2681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2681t_closed)⟩
noncomputable def c2682M : Machine 4 := unpackMachine4 8527877217
noncomputable def c2682tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc0f30fcc3c3000c303030c0330
noncomputable def c2682tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2f334c323ccb0cd33c7cf10334ccd
noncomputable def c2682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2682tll c2682tlr
noncomputable def c2682trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33f3b033cccff0e303bc0e3c38cce
noncomputable def c2682trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f003f00f0c3c0cf
noncomputable def c2682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2682trl c2682trr
noncomputable def c2682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2682tl c2682tr
noncomputable def c2682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2682t⟩
theorem c2682tll_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tll.values = true := by
  decide +kernel
theorem c2682tlr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tlr.values = true := by
  decide +kernel
theorem c2682tl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2682tll c2682tlr (by decide +kernel) c2682tll_closed c2682tlr_closed
theorem c2682trl_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682trl.values = true := by
  decide +kernel
theorem c2682trr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682trr.values = true := by
  decide +kernel
theorem c2682tr_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2682trl c2682trr (by decide +kernel) c2682trl_closed c2682trr_closed
theorem c2682t_closed : every (GhostNGram.checkLocal c2682M c2682S 1) c2682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2682tl c2682tr (by decide +kernel) c2682tl_closed c2682tr_closed
noncomputable def c2682 : VerifiedNonhalting4 := ⟨c2682M,
  GhostNGram.check_neverHalts c2682M c2682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2682t_closed)⟩
noncomputable def c2683M : Machine 4 := unpackMachine4 8527893217
noncomputable def c2683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333340cf1033373330000c003300ccc000f1
noncomputable def c2683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033cc0f3333cf330e0c03b300e0cc38c033
noncomputable def c2683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2683tl c2683tr
noncomputable def c2683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2683t⟩
theorem c2683tl_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tl.values = true := by
  decide +kernel
theorem c2683tr_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683tr.values = true := by
  decide +kernel
theorem c2683t_closed : every (GhostNGram.checkLocal c2683M c2683S 2) c2683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2683tl c2683tr (by decide +kernel) c2683tl_closed c2683tr_closed
noncomputable def c2683 : VerifiedNonhalting4 := ⟨c2683M,
  GhostNGram.check_neverHalts c2683M c2683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2683t_closed)⟩
noncomputable def c2684M : Machine 4 := unpackMachine4 8527909217
noncomputable def c2684tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3320ccc80ccd333373032cccc000f1000c003300ccc00cf1
noncomputable def c2684tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333c0cf3333ccc0cfccc38c0330c03b300e0cc38c0f3
noncomputable def c2684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2684tl c2684tr
noncomputable def c2684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2684t⟩
theorem c2684tl_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684tl.values = true := by
  decide +kernel
theorem c2684tr_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684tr.values = true := by
  decide +kernel
theorem c2684t_closed : every (GhostNGram.checkLocal c2684M c2684S 2) c2684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2684tl c2684tr (by decide +kernel) c2684tl_closed c2684tr_closed
noncomputable def c2684 : VerifiedNonhalting4 := ⟨c2684M,
  GhostNGram.check_neverHalts c2684M c2684S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2684t_closed)⟩
noncomputable def c2685M : Machine 4 := unpackMachine4 8527941217
noncomputable def c2685tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccf7f0f10ccf4f33dfccc000f1000c033303ccc0f0f1
noncomputable def c2685tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cc033f00ccc0cfcc0c8300e0f3f4fcfdff3f7f00e
noncomputable def c2685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2685tl c2685tr
noncomputable def c2685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c2685t⟩
theorem c2685tl_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tl.values = true := by
  decide +kernel
theorem c2685tr_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685tr.values = true := by
  decide +kernel
theorem c2685t_closed : every (GhostNGram.checkLocal c2685M c2685S 2) c2685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2685tl c2685tr (by decide +kernel) c2685tl_closed c2685tr_closed
noncomputable def c2685 : VerifiedNonhalting4 := ⟨c2685M,
  GhostNGram.check_neverHalts c2685M c2685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2685t_closed)⟩
noncomputable def c2686M : Machine 4 := unpackMachine4 8527949217
noncomputable def c2686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f30fcc033000c0c30f0c3330
noncomputable def c2686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccbcfd30cb0fd33c7cf103f4cfd
noncomputable def c2686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2686tll c2686tlr
noncomputable def c2686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccce3f38f0e3fc8c0ef03bf0e
noncomputable def c2686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30fc3cf3f3c03c0cf
noncomputable def c2686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2686trl c2686trr
noncomputable def c2686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2686tl c2686tr
noncomputable def c2686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2686t⟩
theorem c2686tll_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tll.values = true := by
  decide +kernel
theorem c2686tlr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tlr.values = true := by
  decide +kernel
theorem c2686tl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2686tll c2686tlr (by decide +kernel) c2686tll_closed c2686tlr_closed
theorem c2686trl_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686trl.values = true := by
  decide +kernel
theorem c2686trr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686trr.values = true := by
  decide +kernel
theorem c2686tr_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2686trl c2686trr (by decide +kernel) c2686trl_closed c2686trr_closed
theorem c2686t_closed : every (GhostNGram.checkLocal c2686M c2686S 1) c2686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2686tl c2686tr (by decide +kernel) c2686tl_closed c2686tr_closed
noncomputable def c2686 : VerifiedNonhalting4 := ⟨c2686M,
  GhostNGram.check_neverHalts c2686M c2686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2686t_closed)⟩
noncomputable def c2687M : Machine 4 := unpackMachine4 8527973217
noncomputable def c2687t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033ccccf0c03833ce300cc0ff1033f403f0000c03330003c73032
noncomputable def c2687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2687t⟩
theorem c2687t_closed : every (GhostNGram.checkLocal c2687M c2687S 2) c2687t.values = true := by
  decide +kernel
noncomputable def c2687 : VerifiedNonhalting4 := ⟨c2687M,
  GhostNGram.check_neverHalts c2687M c2687S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2687t_closed)⟩
noncomputable def c2688M : Machine 4 := unpackMachine4 8527981217
noncomputable def c2688tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7f3003c70f10cc333000c0c30f0c0f30
noncomputable def c2688tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff7cfd0ff73fd03f70fdcfc4ff1ffc4cfd
noncomputable def c2688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2688tll c2688tlr
noncomputable def c2688trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce3f38f0efc38cce3fc8c0e30c8f3233cbc0e
noncomputable def c2688trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcfcf00fc0cf333c3cf30f
noncomputable def c2688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c2688trl c2688trr
noncomputable def c2688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2688tl c2688tr
noncomputable def c2688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2688t⟩
theorem c2688tll_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tll.values = true := by
  decide +kernel
theorem c2688tlr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tlr.values = true := by
  decide +kernel
theorem c2688tl_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2688tll c2688tlr (by decide +kernel) c2688tll_closed c2688tlr_closed
theorem c2688trl_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688trl.values = true := by
  decide +kernel
theorem c2688trr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688trr.values = true := by
  decide +kernel
theorem c2688tr_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c2688trl c2688trr (by decide +kernel) c2688trl_closed c2688trr_closed
theorem c2688t_closed : every (GhostNGram.checkLocal c2688M c2688S 1) c2688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2688tl c2688tr (by decide +kernel) c2688tl_closed c2688tr_closed
noncomputable def c2688 : VerifiedNonhalting4 := ⟨c2688M,
  GhostNGram.check_neverHalts c2688M c2688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2688t_closed)⟩
noncomputable def c2689M : Machine 4 := unpackMachine4 8527989217
noncomputable def c2689t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033ccccf0cf38c03303fcf303200fc800f1000c03330033f4300e
noncomputable def c2689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c2689t⟩
theorem c2689t_closed : every (GhostNGram.checkLocal c2689M c2689S 2) c2689t.values = true := by
  decide +kernel
noncomputable def c2689 : VerifiedNonhalting4 := ⟨c2689M,
  GhostNGram.check_neverHalts c2689M c2689S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2689t_closed)⟩
noncomputable def c2690M : Machine 4 := unpackMachine4 8527997217
noncomputable def c2690tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffcb3cf2ccfcb3f32cf0cb3332cc3c80cfd003c400fd0ccc000300c0c03c300fcc33032
noncomputable def c2690tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3ccccf30f3ccf0f3303cc30f3033c03f330ccccf33300cc3c0e0c3383cce330ccc00f
noncomputable def c2690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2690tl c2690tr
noncomputable def c2690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2690t⟩
theorem c2690tl_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tl.values = true := by
  decide +kernel
theorem c2690tr_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690tr.values = true := by
  decide +kernel
theorem c2690t_closed : every (GhostNGram.checkLocal c2690M c2690S 2) c2690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2690tl c2690tr (by decide +kernel) c2690tl_closed c2690tr_closed
noncomputable def c2690 : VerifiedNonhalting4 := ⟨c2690M,
  GhostNGram.check_neverHalts c2690M c2690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2690t_closed)⟩
noncomputable def c2691M : Machine 4 := unpackMachine4 9807893217
noncomputable def c2691tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cb33f2cf0cb3f323c3c800f103c343331000c00c300fcc73032
noncomputable def c2691tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3c3fcf3033ccccf0cf3cc033330cc300ecffc8fff20f038cf33
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2691t⟩
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tl.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tr.values = true := by
  decide +kernel
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 9807973217
noncomputable def c2692tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3323fccb303200cf40f3d3c0c83331003c43031000c00cf00f0c403f1
noncomputable def c2692tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33c33cf33c3cc0cf0c33cc0333003c30ce3f3c8300e0f338c30f
noncomputable def c2692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2692tl c2692tr
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2692t⟩
theorem c2692tl_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692tl.values = true := by
  decide +kernel
theorem c2692tr_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692tr.values = true := by
  decide +kernel
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2692tl c2692tr (by decide +kernel) c2692tl_closed c2692tr_closed
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 21327861217
noncomputable def c2693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x337ff100373f1c3c43f13fc40313fc3ff00fc003033c3cf0cfc00f1
noncomputable def c2693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff03ff0ffc0ccfceff3b03f3338c323038fcd0f373cdff37cce
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2693t⟩
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tl.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693tr.values = true := by
  decide +kernel
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 1) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 21327869217
noncomputable def c2694tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c2694tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf34ff1c3c43f1cfc7ff1
noncomputable def c2694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2694tll c2694tlr
noncomputable def c2694trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3bcce0f3b0ce30c8c0e0338cce
noncomputable def c2694trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3b03300fc0ff
noncomputable def c2694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2694trl c2694trr
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2694t⟩
theorem c2694tll_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tll.values = true := by
  decide +kernel
theorem c2694tlr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tlr.values = true := by
  decide +kernel
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2694tll c2694tlr (by decide +kernel) c2694tll_closed c2694tlr_closed
theorem c2694trl_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694trl.values = true := by
  decide +kernel
theorem c2694trr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694trr.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2694trl c2694trr (by decide +kernel) c2694trl_closed c2694trr_closed
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 21327877217
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc43cdcfc70f10fc4ff1ffc33f03fc3cf000c0cf00fc00f1
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff033c0ff0ff3f38ccef338c323f37fcd303bfce
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 21327893217
noncomputable def c2696tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf0cf3c33f300c3c330f0cccc00f30000c003300ccc03f30
noncomputable def c2696tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcd33f34cccd00f34c3cd003c40cf1ccfc03ff0cffc00ccd
noncomputable def c2696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c2696tll c2696tlr
noncomputable def c2696trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fce300cf30cecf33b33ceccc383f0e0c03b300e0cc3b3f0e
noncomputable def c2696trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc0ff333fcc3ff300fcc33f333ccc3f333fcccf3f
noncomputable def c2696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c2696trl c2696trr
noncomputable def c2696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2696tl c2696tr
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2696t⟩
theorem c2696tll_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tll.values = true := by
  decide +kernel
theorem c2696tlr_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tlr.values = true := by
  decide +kernel
theorem c2696tl_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c2696tll c2696tlr (by decide +kernel) c2696tll_closed c2696tlr_closed
theorem c2696trl_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696trl.values = true := by
  decide +kernel
theorem c2696trr_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696trr.values = true := by
  decide +kernel
theorem c2696tr_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c2696trl c2696trr (by decide +kernel) c2696trl_closed c2696trr_closed
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2696tl c2696tr (by decide +kernel) c2696tl_closed c2696tr_closed
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 21327901217
noncomputable def c2697tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032003c40ff103f343ff0000c033f003fc00f31
noncomputable def c2697tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff303fcc3ff03ffc3fce0ffc8300e0cf38c033
noncomputable def c2697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2697tl c2697tr
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2697t⟩
theorem c2697tl_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697tl.values = true := by
  decide +kernel
theorem c2697tr_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697tr.values = true := by
  decide +kernel
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2697tl c2697tr (by decide +kernel) c2697tl_closed c2697tr_closed
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 21327909217
noncomputable def c2698tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff000fc033f0ccfc03cf0000c030f0cc3c33cf0
noncomputable def c2698tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3233f37303203cc8c3cd003c40ff100f340fcd
noncomputable def c2698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c2698tll c2698tlr
noncomputable def c2698trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033ccf383fcecff3b3cce0c0383f0ecc33833ce
noncomputable def c2698trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff033fcccff30ffccf3f30fcccff3300fcc0ff
noncomputable def c2698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c2698trl c2698trr
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2698t⟩
theorem c2698tll_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698tll.values = true := by
  decide +kernel
theorem c2698tlr_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698tlr.values = true := by
  decide +kernel
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c2698tll c2698tlr (by decide +kernel) c2698tll_closed c2698tlr_closed
theorem c2698trl_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698trl.values = true := by
  decide +kernel
theorem c2698trr_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698trr.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c2698trl c2698trr (by decide +kernel) c2698trl_closed c2698trr_closed
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 21327917217
noncomputable def c2699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f203fc40fcdcc0c83ff0000c033f003fc000f1
noncomputable def c2699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff303fcc3ff03ffcc0330c03833ce0ff380f33
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2699t⟩
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tl.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tr.values = true := by
  decide +kernel
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 21327949217
noncomputable def c2700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc43fdcfc70f10fc4ff1ffc33f03fc3cf000c0cf00fc00f1
noncomputable def c2700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fff3b03303fcccef338c323ff7ffd3038fce
noncomputable def c2700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2700tl c2700tr
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2700t⟩
theorem c2700tl_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tl.values = true := by
  decide +kernel
theorem c2700tr_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700tr.values = true := by
  decide +kernel
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 1) c2700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2700tl c2700tr (by decide +kernel) c2700tl_closed c2700tr_closed
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 21327973217
noncomputable def c2701t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff303fcc3ff0ff38300e0cf38c03303ff400f103fc40ff0000c033f00ffc33032
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2701t⟩
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701t.values = true := by
  decide +kernel
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
