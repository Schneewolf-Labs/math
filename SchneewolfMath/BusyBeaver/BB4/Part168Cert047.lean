import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2691M : Machine 4 := unpackMachine4 20681517217
noncomputable def c2691tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1e1d165d7979e5800078114079600744a6579e580000507400001d164e1575e5800005075e74c0001e04579e5800001405e79e007459580053000001404079e007459580000000000c0000050074593075e7801d1656000000000c501
noncomputable def c2691tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1d79a0000135201e7801d15938001e1d16564e79d7800075939d79e0000164e79e7800005939e79e0001d64e01e6801d14ca9e585000007020001400003039e79e1d165d7901e78745975e5d79e1d165d7914c1400001c0800081d16533a
noncomputable def c2691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 535866377657721) c2691tll c2691tlr
noncomputable def c2691trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x79e00051a5b00078744a696de75e00051a5b75e7401e068cc00004594de2301e7401e068cde79d00781a33005300007445de79a0001d38200001164e200de79d00744c6601e7401d13199d79d00744c6679d6800074e09e7960001d117
noncomputable def c2691trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1e1d14de6b75e7801d379ade79e0074de6b79e7401d379ac079d0074de6b75e7401d379ac079e0074de6b75e78001379ade75e0004de6b01e78001379add79e00781a5b79e780014696c079e00781a5b79e7801e0696de79e0004de6b
noncomputable def c2691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 518548581849691) c2691trl c2691trr
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 536123587695442) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 6 0x1d16401d10001c0000), (unpackWindows 12 3 6 0x79e79d79e01e79e75e00079e79d75e74079d79e58014c000140000), c2691t⟩
theorem c2691tll_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tll.values = true := by
  decide +kernel
theorem c2691tlr_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tlr.values = true := by
  decide +kernel
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 535866377657721) c2691tll c2691tlr (by decide +kernel) c2691tll_closed c2691tlr_closed
theorem c2691trl_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691trl.values = true := by
  decide +kernel
theorem c2691trr_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691trr.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 518548581849691) c2691trl c2691trr (by decide +kernel) c2691trl_closed c2691trr_closed
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 536123587695442) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 20745517217
noncomputable def c2692tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d15ce1500001135b7485d75800785b48005280000140400000000c50101d6000156d21d75800055b480000000000c0000050074572800020744d6d20075800785b48
noncomputable def c2692tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1400002839d75d1e16dd6175d2800077a1452850000070275d74055b7584001d1e16dd6175d2800007954001d0156dd6101d74055b7584075d1e16dd61
noncomputable def c2692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 8014416600629) c2692tll c2692tlr
noncomputable def c2692trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x14a0001d117758480000547d848800000803758480000200c00004573880375d7401e129b882080000080301d74001529b9d75d00054a6e01d7401e129b9220800000803
noncomputable def c2692trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1d6001d149ec021200744d5f75d60000049edd7580001d27b00074745e60ac00081d15d23b75d74001e60ac075d0077982b75d7401de60add6120001e147
noncomputable def c2692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 8096013850667) c2692trl c2692trr
noncomputable def c2692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 125041855086) c2692tl c2692tr
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x1e11d15c001500744744d0001c0000), (unpackWindows 13 3 6 0x1d75d01d74001d75d60075875848014a612212208208200008000140000), c2692t⟩
theorem c2692tll_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692tll.values = true := by
  decide +kernel
theorem c2692tlr_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692tlr.values = true := by
  decide +kernel
theorem c2692tl_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 8014416600629) c2692tll c2692tlr (by decide +kernel) c2692tll_closed c2692tlr_closed
theorem c2692trl_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692trl.values = true := by
  decide +kernel
theorem c2692trr_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692trr.values = true := by
  decide +kernel
theorem c2692tr_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 8096013850667) c2692trl c2692trr (by decide +kernel) c2692trl_closed c2692trr_closed
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 125041855086) c2692tl c2692tr (by decide +kernel) c2692tl_closed c2692tr_closed
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 20873517217
noncomputable def c2693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c8cf31003c40fcd0ffc0c031000c00c300cfc0cc31
noncomputable def c2693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff03c0cc0ff333fc300ecfccb33f2cffc83c0e
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2693t⟩
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693tl.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693tr.values = true := by
  decide +kernel
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 20937517217
noncomputable def c2694tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf31003c40c31330c4c3310ffc00031000c003f00cfc0c031
noncomputable def c2694tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0c83032cc0c83c3230f340fcd03034c0cd33334cfcd
noncomputable def c2694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2694tll c2694tlr
noncomputable def c2694trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3b3ff20c0383c0ecc3cb3cf2cccc83f32cfccb33f2
noncomputable def c2694trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc0cff333fcc3ff0fc0c00ff0000c330303c0cc0ff
noncomputable def c2694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c2694trl c2694trr
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2694t⟩
theorem c2694tll_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694tll.values = true := by
  decide +kernel
theorem c2694tlr_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694tlr.values = true := by
  decide +kernel
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2694tll c2694tlr (by decide +kernel) c2694tll_closed c2694tlr_closed
theorem c2694trl_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694trl.values = true := by
  decide +kernel
theorem c2694trr_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694trr.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c2694trl c2694trr (by decide +kernel) c2694trl_closed c2694trr_closed
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 2) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 21001517217
noncomputable def c2695tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccb3332030c80fcdcc0cb3c3233cc4cc3130cc43ff0000c033f0300c400f1
noncomputable def c2695tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc0ff0030c0cc3333fc300e0f03b33f2cc3cb3cf2cffc80f03
noncomputable def c2695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2695tl c2695tr
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2695t⟩
theorem c2695tl_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695tl.values = true := by
  decide +kernel
theorem c2695tr_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695tr.values = true := by
  decide +kernel
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 2) c2695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2695tl c2695tr (by decide +kernel) c2695tl_closed c2695tr_closed
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 21065517217
noncomputable def c2696tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0c800f103f373032300c4cc31000c033f00ffc0cf31
noncomputable def c2696tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc0f03303fcccff0f0380003ccfcb3ff20c0380c03
noncomputable def c2696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2696tl c2696tr
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2696t⟩
theorem c2696tl_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tl.values = true := by
  decide +kernel
theorem c2696tr_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tr.values = true := by
  decide +kernel
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2696tl c2696tr (by decide +kernel) c2696tl_closed c2696tr_closed
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 21193517217
noncomputable def c2697t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303ff30320c0380f33300c400f1000c033f00ffc00fcd
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2697t⟩
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697t.values = true := by
  decide +kernel
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 21577517217
noncomputable def c2698tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff1333c4c3f1303c4cf31003c40cf1330c73ff0300c733f0000c033f00ffc0c331
noncomputable def c2698tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccccb3f32cc0c80fcd33f373c3233334c0cd03334cf0d33034c30d00334c3cd
noncomputable def c2698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2698tll c2698tlr
noncomputable def c2698trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf33b33cecfc3b330e0fc3b30cecf03b300e0f03b3ff2cf3cb33f20c038330e
noncomputable def c2698trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff303fc3f33cfcccccffccccc03330cccc3c330c0cf3033cf0cc0f33
noncomputable def c2698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2698trl c2698trr
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2698t⟩
theorem c2698tll_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698tll.values = true := by
  decide +kernel
theorem c2698tlr_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698tlr.values = true := by
  decide +kernel
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2698tll c2698tlr (by decide +kernel) c2698tll_closed c2698tlr_closed
theorem c2698trl_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698trl.values = true := by
  decide +kernel
theorem c2698trr_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698trr.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2698trl c2698trr (by decide +kernel) c2698trl_closed c2698trr_closed
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 21641517217
noncomputable def c2699t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3303fc0f3303fc8300e00fcc0fcdcc0c8c031000c033f0003c40cf2
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2699t⟩
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699t.values = true := by
  decide +kernel
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 21705517217
noncomputable def c2700t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc0ff03ccc0cf300fcc0fcdcc0c8c031000c033f0003c4300e
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2700t⟩
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700t.values = true := by
  decide +kernel
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 20489533297
noncomputable def c2701t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff03ff730320c038c031000c033f00cf3000f1
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2701t⟩
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701t.values = true := by
  decide +kernel
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 20489533377
noncomputable def c2702tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30c0c3333ccccfc0ff000c0c300fc3ff0
noncomputable def c2702tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303dcfc4ff1ffc70f100c703103c43f1
noncomputable def c2702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2702tll c2702tlr
noncomputable def c2702trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e30c800ec038ffdc3f43fdcff7ffd
noncomputable def c2702trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f3bfce03fcccecc38f0efc3bcce
noncomputable def c2702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2702trl c2702trr
noncomputable def c2702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2702tl c2702tr
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2702t⟩
theorem c2702tll_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tll.values = true := by
  decide +kernel
theorem c2702tlr_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tlr.values = true := by
  decide +kernel
theorem c2702tl_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2702tll c2702tlr (by decide +kernel) c2702tll_closed c2702tlr_closed
theorem c2702trl_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702trl.values = true := by
  decide +kernel
theorem c2702trr_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702trr.values = true := by
  decide +kernel
theorem c2702tr_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2702trl c2702trr (by decide +kernel) c2702trl_closed c2702trr_closed
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2702tl c2702tr (by decide +kernel) c2702tl_closed c2702tr_closed
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 20489533397
noncomputable def c2703tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00f3c33cf00cfc330f0000c330300c3c00cf0
noncomputable def c2703tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c733cc300c73ccc0c33330cc0f33033cc
noncomputable def c2703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c2703tll c2703tlr
noncomputable def c2703trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303230ff40ffd33ff4c0fd300f4c33d33cf403fd
noncomputable def c2703trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc0f3f33cfc033f0c3383cce300fcc33f
noncomputable def c2703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2703trl c2703trr
noncomputable def c2703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2703tl c2703tr
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2703t⟩
theorem c2703tll_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tll.values = true := by
  decide +kernel
theorem c2703tlr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tlr.values = true := by
  decide +kernel
theorem c2703tl_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c2703tll c2703tlr (by decide +kernel) c2703tll_closed c2703tlr_closed
theorem c2703trl_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703trl.values = true := by
  decide +kernel
theorem c2703trr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703trr.values = true := by
  decide +kernel
theorem c2703tr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2703trl c2703trr (by decide +kernel) c2703trl_closed c2703trr_closed
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2703tl c2703tr (by decide +kernel) c2703tl_closed c2703tr_closed
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 20489533497
noncomputable def c2704t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3ff30320c038c0ff300c400f1000c033f00cff00ffd
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2704t⟩
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704t.values = true := by
  decide +kernel
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 20489533577
noncomputable def c2705tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcffc0c3c33f33f000c0c300fc0ff0
noncomputable def c2705tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dcfc4ff1ffc70f1fff303103c43f1
noncomputable def c2705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2705tll c2705tlr
noncomputable def c2705trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcefff4c32303b3fd03f70fd0ff4ffd
noncomputable def c2705trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fffce03ff3ce333bcce0f38fce
noncomputable def c2705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2705trl c2705trr
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2705t⟩
theorem c2705tll_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tll.values = true := by
  decide +kernel
theorem c2705tlr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tlr.values = true := by
  decide +kernel
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2705tll c2705tlr (by decide +kernel) c2705tll_closed c2705tlr_closed
theorem c2705trl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705trl.values = true := by
  decide +kernel
theorem c2705trr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705trr.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2705trl c2705trr (by decide +kernel) c2705trl_closed c2705trr_closed
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 20489533597
noncomputable def c2706tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f1ccff03ffccfff3303ccc3f00ff0000c033f00ffc033fc
noncomputable def c2706tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff0ff38c0ff30fff30320c0380ffd303f4c3fd33ff433ce
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2706t⟩
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tl.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tr.values = true := by
  decide +kernel
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 20489541377
noncomputable def c2707tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x19360007452643c97c01d14991525f0074526458d8001d14990f54949d45b580000000000c00000500745b2800f2527516d61554949d45b58
noncomputable def c2707tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x745b3c54d819000005010000000031404014a000005015497d27514991636049d4526464d812751499097d900000501
noncomputable def c2707tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 266491074466404) c2707tlll c2707tllr
noncomputable def c2707tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1554945275f4555555d45b549403c90001df453d525149d7d1403d57516d52558d800000647593600000191d0003dd45b5494f5557516d525
noncomputable def c2707tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3c01d125b497d949d44d493606527513524f25649d44d495495801d1352497d900744d493606401d13525525649d44d49
noncomputable def c2707tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 266451188731209) c2707tlrl c2707tlrr
noncomputable def c2707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 266489835821341) c2707tll c2707tlr
noncomputable def c2707trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x5285000007025497dd45265d563607514997564d81d45265d563601d1499753d555275125b5555549d4496d5497c745265d593601d149975
noncomputable def c2707trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x81935149d8118958d452760467d935149d8119f64d0001e0468191400001c08000500000a0e256340007811a064d0001e046
noncomputable def c2707trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 552251189888770) c2707trll c2707trlr
noncomputable def c2707trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x958d75149d822563474527609f64d1d149d828193474527608f5497514967e3d524745259f955491d14967e00f25d45259f955497514967e
noncomputable def c2707trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x36065149d44dd52564527513725f65149d44dcd8190001d11781935d4527608014a0001d11725f640007445cf25645275137
noncomputable def c2707trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 552287513910658) c2707trrl c2707trrr
noncomputable def c2707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4162311198334) c2707trl c2707trr
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4214601566573) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x1149d75148745249d4401d10001c0000), (unpackWindows 21 3 6 0x1936058d81525f3c97cd81925f6552563c95955553d55403d50003e064d7d934958d0052955493d52403c9000140000), c2707t⟩
theorem c2707tlll_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tlll.values = true := by
  decide +kernel
theorem c2707tllr_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tllr.values = true := by
  decide +kernel
theorem c2707tll_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 266491074466404) c2707tlll c2707tllr (by decide +kernel) c2707tlll_closed c2707tllr_closed
theorem c2707tlrl_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tlrl.values = true := by
  decide +kernel
theorem c2707tlrr_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tlrr.values = true := by
  decide +kernel
theorem c2707tlr_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 266451188731209) c2707tlrl c2707tlrr (by decide +kernel) c2707tlrl_closed c2707tlrr_closed
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 266489835821341) c2707tll c2707tlr (by decide +kernel) c2707tll_closed c2707tlr_closed
theorem c2707trll_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707trll.values = true := by
  decide +kernel
theorem c2707trlr_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707trlr.values = true := by
  decide +kernel
theorem c2707trl_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 552251189888770) c2707trll c2707trlr (by decide +kernel) c2707trll_closed c2707trlr_closed
theorem c2707trrl_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707trrl.values = true := by
  decide +kernel
theorem c2707trrr_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707trrr.values = true := by
  decide +kernel
theorem c2707trr_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 552287513910658) c2707trrl c2707trrr (by decide +kernel) c2707trrl_closed c2707trrr_closed
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4162311198334) c2707trl c2707trr (by decide +kernel) c2707trl_closed c2707trr_closed
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4214601566573) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 20489541577
noncomputable def c2708tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c400f13cff3f3fc300c7f3f00cff333f0000c033f03cfc333fc
noncomputable def c2708tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff733fdc0ff4c3fdf0ff4f0fdfc3f430fd3c0f7f03dcc3f403fd
noncomputable def c2708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2708tll c2708tlr
noncomputable def c2708trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c8300e3fff7fffdcc0cbcffd0fff70ffdfcff40ffd33ff73ffd
noncomputable def c2708trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3ffffce303ffc0ff0ff3b3fcec3f38cfcef3f38ffce
noncomputable def c2708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c2708trl c2708trr
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2708t⟩
theorem c2708tll_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708tll.values = true := by
  decide +kernel
theorem c2708tlr_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708tlr.values = true := by
  decide +kernel
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2708tll c2708tlr (by decide +kernel) c2708tll_closed c2708tlr_closed
theorem c2708trl_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708trl.values = true := by
  decide +kernel
theorem c2708trr_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708trr.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c2708trl c2708trr (by decide +kernel) c2708trl_closed c2708trr_closed
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 2) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 20489541597
noncomputable def c2709tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4eee0000a076dd80f19dc01540000a076ddd6759b47a7759d66d0aadd6759b47a7603c6770aadc6759b4000b59d72a1e9dc6759b4001f59d66900000000180000159d4600007c6759a4000a03c72a36ddc6759b4
noncomputable def c2709tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdb7719d5b35e9dc6756cd2ab719d5b34aad80f16cd6eda001f715e9d80f16cddb7603c5b353b68007dc5db760002e740f48007dc500013ae5e54000000328100013a8ca040001e397957a760002e755b68007dc5
noncomputable def c2709tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1905757520513) c2709tll c2709tlr
noncomputable def c2709trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a8a0000e08007c6754e5001f59d5395bb6ceb3dd54edb3acf7555b6ceb3dd5001e03c53940f4ceb3dd556da78cf755bb69e33dd5015478cf754aadd6756cddb7759d5b340f49e33dd54eda78cf7540554eb3dd5
noncomputable def c2709trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6edb3acebbd3b6ceb3aef56db3acebbc0f4ceb3aef56da78cebbdbb69e33aef01553acebbc0f49e33aef6eee001e25c0004eb3abf0154001e25c002800050e000b19d5438002d67550e4eee001e25d3b69e33aef
noncomputable def c2709tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3810307081090) c2709trl c2709trr
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2103953544909) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x159d633aceb33c6603c40038000), (unpackWindows 13 3 5 0x6dbb2ab6f4edbbba777001eddb55b6a76d015407a40028000), c2709t⟩
theorem c2709tll_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tll.values = true := by
  decide +kernel
theorem c2709tlr_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tlr.values = true := by
  decide +kernel
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1905757520513) c2709tll c2709tlr (by decide +kernel) c2709tll_closed c2709tlr_closed
theorem c2709trl_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709trl.values = true := by
  decide +kernel
theorem c2709trr_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709trr.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3810307081090) c2709trl c2709trr (by decide +kernel) c2709trl_closed c2709trr_closed
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2103953544909) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 20489549217
noncomputable def c2710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1c0f73f1c3c43f13fc7ff0c0c73f000c03f03fc00f1
noncomputable def c2710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff338fceff38c323038ffd0ff73fdfff4cce
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2710t⟩
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tl.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tr.values = true := by
  decide +kernel
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 20489557237
noncomputable def c2711t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0ff0cfff3032003c40ffd0c03803cc03f30000c000c033f000330c031
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2711t⟩
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711t.values = true := by
  decide +kernel
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 20489557277
noncomputable def c2712tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc033f0ccfc0c3f0000c003f0c0fc3c3f0
noncomputable def c2712tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f330fcc33f33c0cc0033300cc303300fcc
noncomputable def c2712tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c2712tlll c2712tllr
noncomputable def c2712tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f4fff1fffc43ff133fc7cff1cffc40ff1003c700f1000c73fcc3ff33ffcc300c70ff1
noncomputable def c2712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c2712tll c2712tlr
noncomputable def c2712trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3b000e0c03b3032ffff430320003b3ffdf3ff43ffdc3ff4c0fdf03f40ffd33ff4fffd
noncomputable def c2712trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfff33ff3cfffc0ffc03fcc0ff0cfff303ffcf38303fccf38c3cef0f3833ce3cf3800ff
noncomputable def c2712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c2712trl c2712trr
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2712t⟩
theorem c2712tlll_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tlll.values = true := by
  decide +kernel
theorem c2712tllr_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tllr.values = true := by
  decide +kernel
theorem c2712tll_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c2712tlll c2712tllr (by decide +kernel) c2712tlll_closed c2712tllr_closed
theorem c2712tlr_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tlr.values = true := by
  decide +kernel
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c2712tll c2712tlr (by decide +kernel) c2712tll_closed c2712tlr_closed
theorem c2712trl_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712trl.values = true := by
  decide +kernel
theorem c2712trr_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712trr.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c2712trl c2712trr (by decide +kernel) c2712trl_closed c2712trr_closed
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 20489557337
noncomputable def c2713tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd37478ae4f00001e2b93c015078ae4f10dd1e2b93c000a03c6e80002c572ba0000000006000004572180000125c8600002c972ba0
noncomputable def c2713tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6e9a03c6fa10dd0015964d3740056590a8680f1be80151592e4f10dd564b93c0150b92e4f10dd2e4b93cd374b92e4f34dd564b93c
noncomputable def c2713tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48544060) c2713tlll c2713tllr
noncomputable def c2713tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x78dde574dd00002810000000ca040002e432812a1a0acafa1ba682b2be86e9b15cafa0a86c972be86e9b25cafa00540000281
noncomputable def c2713tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x34dd56577b5d374b95ded405456577b54375595ded40542e577b5015078dded50dd1e377b5d37478dded50dd2e577b5
noncomputable def c2713tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48592789) c2713tlrl c2713tlrr
noncomputable def c2713tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723372157928) c2713tll c2713tlr
noncomputable def c2713trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd375592db274dd2e4b6c90151592db250dd564b6c9d37478adb240542e4b6c9d374001f3140541e2b6c9437478adb250dd2e4b6c9
noncomputable def c2713trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa86c572d2e000b25c9038a8680f1d2e6e9a03c74b8002800040ed3740055b24a8280003826e8a0000e08002c57240e
noncomputable def c2713trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1158835951305) c2713trll c2713trlr
noncomputable def c2713trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e03c577d0dd0007897d374001e25dbac8000a9f6e9a0acb4b9ba68000d562a1b25cb4b9ba6c972d2e2a1a0acb4b80540007897
noncomputable def c2713trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ba782b25df2a1f25c977dba7c9725df2a1e0ac977dba7c5725df6e9e03c577c007c5725df2a1f15c977c007c9725df
noncomputable def c2713trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723568760287) c2713trrl c2713trrr
noncomputable def c2713tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1900193197358) c2713trl c2713trr
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1158835895493) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xa82b292e515c8078d64b5c9678ac0038000), (unpackWindows 7 3 5 0x1a6e90dd374d2a1a02a00028000), c2713t⟩
theorem c2713tlll_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713tlll.values = true := by
  decide +kernel
theorem c2713tllr_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713tllr.values = true := by
  decide +kernel
theorem c2713tll_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48544060) c2713tlll c2713tllr (by decide +kernel) c2713tlll_closed c2713tllr_closed
theorem c2713tlrl_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713tlrl.values = true := by
  decide +kernel
theorem c2713tlrr_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713tlrr.values = true := by
  decide +kernel
theorem c2713tlr_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48592789) c2713tlrl c2713tlrr (by decide +kernel) c2713tlrl_closed c2713tlrr_closed
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723372157928) c2713tll c2713tlr (by decide +kernel) c2713tll_closed c2713tlr_closed
theorem c2713trll_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713trll.values = true := by
  decide +kernel
theorem c2713trlr_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713trlr.values = true := by
  decide +kernel
theorem c2713trl_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1158835951305) c2713trll c2713trlr (by decide +kernel) c2713trll_closed c2713trlr_closed
theorem c2713trrl_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713trrl.values = true := by
  decide +kernel
theorem c2713trrr_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713trrr.values = true := by
  decide +kernel
theorem c2713trr_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723568760287) c2713trrl c2713trrr (by decide +kernel) c2713trrl_closed c2713trrr_closed
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1900193197358) c2713trl c2713trr (by decide +kernel) c2713trl_closed c2713trr_closed
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1158835895493) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 20489557357
noncomputable def c2714tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c40fcc33f30c0cc000c033f003fc0c3cc
noncomputable def c2714tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff4c3fd03ff40ff103cc43f31003c4c0fd
noncomputable def c2714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c2714tll c2714tlr
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfffc0fff0fffc33ff303ff30ffccffc3fce0c03833ce0ffc8f0f20cfc8f3f23ffcb303f
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2714t⟩
theorem c2714tll_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714tll.values = true := by
  decide +kernel
theorem c2714tlr_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714tlr.values = true := by
  decide +kernel
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c2714tll c2714tlr (by decide +kernel) c2714tll_closed c2714tlr_closed
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 2) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 20489557437
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc031fc3f033fc03ff3f03c000c3f0300cfc0f0fc
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff03f303ff30323c3f7f0fd03ff4300e
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 2) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 20489557477
noncomputable def c2716tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff4c031003c4c0fd303f00ffc000c033f0ccfc0cffc
noncomputable def c2716tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ffcc0fcc0ff0cffc33cecc0c8300ecc03b33ce
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2716t⟩
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tl.values = true := by
  decide +kernel
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tr.values = true := by
  decide +kernel
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 20489557497
noncomputable def c2717t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfff30320c038c0ff300c400f1000c033f003ff00ffd
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2717t⟩
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 2) c2717t.values = true := by
  decide +kernel
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 20489557537
noncomputable def c2718tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd30ff400f133ff0c03103fc4c0fc30ff00ff0000c033f00ffc00ffc
noncomputable def c2718tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff3fffcc3fc33ffccffc3fcecc0fc300e33ff730320cf38c0ff
noncomputable def c2718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2718tl c2718tr
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2718t⟩
theorem c2718tl_closed : every (GhostNGram.checkLocal c2718M c2718S 2) c2718tl.values = true := by
  decide +kernel
theorem c2718tr_closed : every (GhostNGram.checkLocal c2718M c2718S 2) c2718tr.values = true := by
  decide +kernel
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 2) c2718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2718tl c2718tr (by decide +kernel) c2718tl_closed c2718tr_closed
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 20489573217
noncomputable def c2719t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fc33ce0ff3b303203ff4cffd0c038c0fd003c40ff10ffc000300cfc00ff0300c4c3fd
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2719t⟩
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 2) c2719t.values = true := by
  decide +kernel
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 20489581217
noncomputable def c2720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc4cf1f3c73f103c7ff0c0c73f000c03f03fc30f1
noncomputable def c2720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f38ccef33bfce303bffd30cb3fdc3f43fd3ff7c0e
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2720t⟩
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tl.values = true := by
  decide +kernel
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tr.values = true := by
  decide +kernel
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 20617589217
noncomputable def c2721t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3303ff303203fc8300e003c403fd000c033f0300c40ffd
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2721t⟩
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 2) c2721t.values = true := by
  decide +kernel
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 20681589217
noncomputable def c2722t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0ff03f380fc30c03803f203fc803ce03ff400fd00ff4c031000c033f0003c73032
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2722t⟩
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 2) c2722t.values = true := by
  decide +kernel
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 20745589217
noncomputable def c2723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff4c0fd30ff40ffd300c400f1000c033f003fc00ff1
noncomputable def c2723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0fc3303fc03ff0c03833ce0cfc80ff20ffc83fce
noncomputable def c2723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2723tl c2723tr
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2723t⟩
theorem c2723tl_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723tl.values = true := by
  decide +kernel
theorem c2723tr_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723tr.values = true := by
  decide +kernel
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 2) c2723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2723tl c2723tr (by decide +kernel) c2723tl_closed c2723tr_closed
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 20873589217
noncomputable def c2724tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10ffc33ff0300c733f0000c00f300cfc00ff0
noncomputable def c2724tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303230ff40ffd33ff4c03d30fc40ff133fc4c0fd
noncomputable def c2724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2724tll c2724tlr
noncomputable def c2724trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cecffc8300e0fc380ff2cc3c833f2ccfc83ff2
noncomputable def c2724trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffc0fc3ccf383fcecff38c0ff
noncomputable def c2724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c2724trl c2724trr
noncomputable def c2724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2724tl c2724tr
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2724t⟩
theorem c2724tll_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tll.values = true := by
  decide +kernel
theorem c2724tlr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tlr.values = true := by
  decide +kernel
theorem c2724tl_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2724tll c2724tlr (by decide +kernel) c2724tll_closed c2724tlr_closed
theorem c2724trl_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724trl.values = true := by
  decide +kernel
theorem c2724trr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724trr.values = true := by
  decide +kernel
theorem c2724tr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c2724trl c2724trr (by decide +kernel) c2724trl_closed c2724trr_closed
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2724tl c2724tr (by decide +kernel) c2724tl_closed c2724tr_closed
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 20937589217
noncomputable def c2725tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f4c3fd300c40f31000c033f003fc000f1
noncomputable def c2725tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc3fce03f0cc0ff0ffc8300ecc0c833f203fc833ce
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2725t⟩
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725tl.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725tr.values = true := by
  decide +kernel
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 2) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 21001589217
noncomputable def c2726t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc3303fc300e03cc80ff20330c0ffdcc0c8c031000c033f0003c40332
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2726t⟩
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 2) c2726t.values = true := by
  decide +kernel
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 21065589217
noncomputable def c2727tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c32cfcc800f103ff73032300c4cc31000c033f00ffc0cf31
noncomputable def c2727tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccff33ffc0f0303f0cc0ff0f038000303fcb3ff20c0380c03
noncomputable def c2727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2727tl c2727tr
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2727t⟩
theorem c2727tl_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tl.values = true := by
  decide +kernel
theorem c2727tr_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727tr.values = true := by
  decide +kernel
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 2) c2727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2727tl c2727tr (by decide +kernel) c2727tl_closed c2727tr_closed
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 21257589217
noncomputable def c2728t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fccc0ff0c03b303203fc80fce03ff403fd0cff4c031000c033f0003c43ffd
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2728t⟩
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 2) c2728t.values = true := by
  decide +kernel
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 21321589217
noncomputable def c2729tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff4c0fd30ff40ffd300c400f1000c033f003fc00ff1
noncomputable def c2729tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0ff380ff3303fc300e0cfc80ff20ffc833ce
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2729t⟩
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tl.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tr.values = true := by
  decide +kernel
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 21513589217
noncomputable def c2730tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff4c0fd30ff40ffd300c400f1000c033f003fc00ff1
noncomputable def c2730tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0ff380ff3303fc300e0cfc80ff20ffc833ce
noncomputable def c2730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2730tl c2730tr
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2730t⟩
theorem c2730tl_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730tl.values = true := by
  decide +kernel
theorem c2730tr_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730tr.values = true := by
  decide +kernel
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2730tl c2730tr (by decide +kernel) c2730tl_closed c2730tr_closed
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 21577589217
noncomputable def c2731tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff4c0fd30ff40ffd300c400f1000c033f003fc00ff1
noncomputable def c2731tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0ff380ff3303fc300e0cfc80ff20ffc833ce
noncomputable def c2731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2731tl c2731tr
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2731t⟩
theorem c2731tl_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731tl.values = true := by
  decide +kernel
theorem c2731tr_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731tr.values = true := by
  decide +kernel
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 2) c2731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2731tl c2731tr (by decide +kernel) c2731tl_closed c2731tr_closed
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 21641589217
noncomputable def c2732t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc0ff20c0380ff3003c40ffd000c033f0300c73032
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2732t⟩
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 2) c2732t.values = true := by
  decide +kernel
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 21705589217
noncomputable def c2733t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc0ff20c0380ff3003c40ffd000c033f0300c73032
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2733t⟩
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 2) c2733t.values = true := by
  decide +kernel
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 20617597217
noncomputable def c2734t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303ff30320c0380fc3003c403fd000c033f0300c40ffd
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2734t⟩
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734t.values = true := by
  decide +kernel
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 20681597217
noncomputable def c2735tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc6240002a7718900002810000000ca040001e37795c63003c6f2378c00f1bc80000000060000280f1bb0463003c6f200560000281
noncomputable def c2735tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc48a0000e0b78c1e37de1c6f078df784ac28000382023078df78518c1e37de1c6d8001fb151890007ec5022403c577718c1e37de1
noncomputable def c2735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3816346880669) c2735tll c2735tlr
noncomputable def c2735trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x11bbd00f78d80f165e4630001e5db1bc0007976de30000255918d80f165e023003c64b80041e3793ec630000255b18d80f165e
noncomputable def c2735trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x23003f712f18c0015c4bde30005712f1bc0015c4bde3603f70cc0041e2bc4bc624001e25d18d80fdc33c63603f70cd18c0015c4b
noncomputable def c2735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085480087) c2735trl c2735trr
noncomputable def c2735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c2735tl c2735tr
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c6e03c40038000), (unpackWindows 13 3 5 0x6f1bc6368c6f1bc6f18c6308c6008c6312015800200028000), c2735t⟩
theorem c2735tll_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tll.values = true := by
  decide +kernel
theorem c2735tlr_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tlr.values = true := by
  decide +kernel
theorem c2735tl_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3816346880669) c2735tll c2735tlr (by decide +kernel) c2735tll_closed c2735tlr_closed
theorem c2735trl_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735trl.values = true := by
  decide +kernel
theorem c2735trr_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735trr.values = true := by
  decide +kernel
theorem c2735tr_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085480087) c2735trl c2735trr (by decide +kernel) c2735trl_closed c2735trr_closed
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 2) c2735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c2735tl c2735tr (by decide +kernel) c2735tl_closed c2735tr_closed
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 20745597217
noncomputable def c2736tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd33ff40ff1303f4c3fd0ffc0c031000c033f003fc000f1
noncomputable def c2736tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff0cf0c0fc30c03833ce0ff383fc3
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2736t⟩
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tl.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tr.values = true := by
  decide +kernel
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 20937597217
noncomputable def c2737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff4cffd333f40f3d303f4c3fd003c4033103cc40ff0000c033f0300c40ff1
noncomputable def c2737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff0ff0c33c303f0cc0ff0ff38300e0cf3833f20c3c83cf20ffc80cc3
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2737t⟩
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737tl.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737tr.values = true := by
  decide +kernel
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 2) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 21001597217
noncomputable def c2738t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0cc0ff03cc8300e0330c0ffdcc0c8c031000c033f0003c40332
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2738t⟩
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 2) c2738t.values = true := by
  decide +kernel
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 21065597217
noncomputable def c2739tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c32cfcc800f103ff73032300c4cc31000c033f00ffc0cf31
noncomputable def c2739tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc0fc3303fcccff0000c0c03cffc8300e0f0380f03
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2739t⟩
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739tl.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739tr.values = true := by
  decide +kernel
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 2) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 21577597217
noncomputable def c2740tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff4c0fd30ff400f1000c033f0300c40ff1
noncomputable def c2740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc0ff30ffcc3fcecc0c8300e0cf3833f3
noncomputable def c2740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2740tl c2740tr
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2740t⟩
theorem c2740tl_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tl.values = true := by
  decide +kernel
theorem c2740tr_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740tr.values = true := by
  decide +kernel
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 2) c2740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2740tl c2740tr (by decide +kernel) c2740tl_closed c2740tr_closed
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 21641597217
noncomputable def c2741t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fc0ff20c0380ff3003c40ffd000c033f0300c73032
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2741t⟩
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 2) c2741t.values = true := by
  decide +kernel
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 21705597217
noncomputable def c2742t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ffcc0c8300e03fcc00f1000c033f0300c40ffd
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2742t⟩
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742t.values = true := by
  decide +kernel
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 21769453217
noncomputable def c2743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fff3380ff303b00d30c8cce3fc43f1cfc40f100c3031c3c7ff1
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2743t⟩
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  decide +kernel
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 22153469217
noncomputable def c2744tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c43f1c3c733103c4cf1c0c7f3000c733000c03303cc0331
noncomputable def c2744tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd00cbccdc334ccd0f3430dcc3400d3fc7ff1c0340cd
noncomputable def c2744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2744tll c2744tlr
noncomputable def c2744trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3bf0e0c38c0ef03b30e00383f23fc80f20cc8f3233cb00e
noncomputable def c2744trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ff0f0f3c3c3fffce030c3ce333bcce3f3b0c3
noncomputable def c2744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2744trl c2744trr
noncomputable def c2744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2744tl c2744tr
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2744t⟩
theorem c2744tll_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tll.values = true := by
  decide +kernel
theorem c2744tlr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tlr.values = true := by
  decide +kernel
theorem c2744tl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2744tll c2744tlr (by decide +kernel) c2744tll_closed c2744tlr_closed
theorem c2744trl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744trl.values = true := by
  decide +kernel
theorem c2744trr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744trr.values = true := by
  decide +kernel
theorem c2744tr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2744trl c2744trr (by decide +kernel) c2744trl_closed c2744trr_closed
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2744tl c2744tr (by decide +kernel) c2744tl_closed c2744tr_closed
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 22793469217
noncomputable def c2745tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ff000c03f0cfc3ff0
noncomputable def c2745tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340cdc33400dcfc4ff1ffc700d
noncomputable def c2745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2745tll c2745tlr
noncomputable def c2745trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce30380cec338c323f37fcd00c800e
noncomputable def c2745trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0f303fffce0f3b3ce3f380f3
noncomputable def c2745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2745trl c2745trr
noncomputable def c2745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2745tl c2745tr
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2745t⟩
theorem c2745tll_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tll.values = true := by
  decide +kernel
theorem c2745tlr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tlr.values = true := by
  decide +kernel
theorem c2745tl_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2745tll c2745tlr (by decide +kernel) c2745tll_closed c2745tlr_closed
theorem c2745trl_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745trl.values = true := by
  decide +kernel
theorem c2745trr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745trr.values = true := by
  decide +kernel
theorem c2745tr_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2745trl c2745trr (by decide +kernel) c2745trl_closed c2745trr_closed
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2745tl c2745tr (by decide +kernel) c2745tl_closed c2745tr_closed
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 21833477217
noncomputable def c2746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc00303fccce30c8c0ef33bff1cfc4ff1c3c4030c0c40f10fc700d
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2746t⟩
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  decide +kernel
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 22473477217
noncomputable def c2747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373f13fc7ff103c70f100c0c30c0c43f1
noncomputable def c2747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00cc03f03fcccec334c32303bcce
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2747t⟩
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  decide +kernel
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
