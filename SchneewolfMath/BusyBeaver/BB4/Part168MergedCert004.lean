import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2748M : Machine 4 := unpackMachine4 22153509217
noncomputable def c2748tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c400f1303c40cf1330c4c331000c00330300c4cf31
noncomputable def c2748tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0dcffc4c00df0034cff130fc433f1ccfc43ff1
noncomputable def c2748tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2748tlll c2748tllr
noncomputable def c2748tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdf0334cccdf3337cf0d30c37c30d33c34c0cd
noncomputable def c2748tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc323c0c83c32cf0c83032f0f34cfcdf3f373032
noncomputable def c2748tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2748tlrl c2748tlrr
noncomputable def c2748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248845) c2748tll c2748tlr
noncomputable def c2748trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f23fccb30f2cf3c83f32cccc8f33203ccb3f32
noncomputable def c2748trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ceccc383f0ecfc3b3c0e0c03b300e0f038330e
noncomputable def c2748trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2748trll c2748trlr
noncomputable def c2748trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc33cf3b3fce3ff38fcce3c3383ccecf33b33ce
noncomputable def c2748trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff0f3ff3cff30ffc0cff303fc30ffcc3fcccff
noncomputable def c2748trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c2748trrl c2748trrr
noncomputable def c2748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2748trl c2748trr
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c2748t⟩
theorem c2748tlll_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tlll.values = true := by
  decide +kernel
theorem c2748tllr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tllr.values = true := by
  decide +kernel
theorem c2748tll_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2748tlll c2748tllr (by decide +kernel) c2748tlll_closed c2748tllr_closed
theorem c2748tlrl_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tlrl.values = true := by
  decide +kernel
theorem c2748tlrr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tlrr.values = true := by
  decide +kernel
theorem c2748tlr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2748tlrl c2748tlrr (by decide +kernel) c2748tlrl_closed c2748tlrr_closed
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248845) c2748tll c2748tlr (by decide +kernel) c2748tll_closed c2748tlr_closed
theorem c2748trll_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748trll.values = true := by
  decide +kernel
theorem c2748trlr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748trlr.values = true := by
  decide +kernel
theorem c2748trl_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2748trll c2748trlr (by decide +kernel) c2748trll_closed c2748trlr_closed
theorem c2748trrl_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748trrl.values = true := by
  decide +kernel
theorem c2748trrr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748trrr.values = true := by
  decide +kernel
theorem c2748trr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c2748trrl c2748trrr (by decide +kernel) c2748trrl_closed c2748trrr_closed
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2748trl c2748trr (by decide +kernel) c2748trl_closed c2748trr_closed
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 22793509217
noncomputable def c2749tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c34cc0df3034c00d03fc43ff1f003403f133cc400f1330c4003000fc0c03130cc433f1
noncomputable def c2749tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c32cc0c8f032f3f37c3cd33f34303200f34cccdf3334c0cd33c37cf0df0334c3cd
noncomputable def c2749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c2749tll c2749tlr
noncomputable def c2749trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ce0c0383c0eccfcb30f2cf3cb3ff2cfcc80f320fccb33323f0c833323ccc8ff32
noncomputable def c2749trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff0f3fcc3ff033fcc0ff0c3fcccff033cc3fce3ff3833ce0f338fcce3cf3800ff
noncomputable def c2749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c2749trl c2749trr
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c2749t⟩
theorem c2749tll_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tll.values = true := by
  decide +kernel
theorem c2749tlr_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tlr.values = true := by
  decide +kernel
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c2749tll c2749tlr (by decide +kernel) c2749tll_closed c2749tlr_closed
theorem c2749trl_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749trl.values = true := by
  decide +kernel
theorem c2749trr_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749trr.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c2749trl c2749trr (by decide +kernel) c2749trl_closed c2749trr_closed
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 21833557217
noncomputable def c2750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f100c3030c0c4cf1
noncomputable def c2750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff338c0303ffc0ec0f4c323038cce
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2750t⟩
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tl.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tr.values = true := by
  decide +kernel
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 22473557217
noncomputable def c2751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f73f13fc7ff103c70f100c3c30c0c43f1
noncomputable def c2751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30cfc3f03fcccef3f4c32303bcce
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2751t⟩
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tl.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tr.values = true := by
  decide +kernel
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 22153589217
noncomputable def c2752tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff1300f4cff1ccfc40ff10ffc40cf130fc4c031000c00f30003c433f1
noncomputable def c2752tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c833f2cc0c830f2cc3c80ffd33ff4c3fd303f7c0fdf0ff7cffd
noncomputable def c2752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2752tll c2752tlr
noncomputable def c2752trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf38f3cecc338f0ce0cf38fff20c0383ff23cfc80ff2cffc83f0e
noncomputable def c2752trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff3fffccffc0fff33ffc03ff30ffc0fc3cff38ffce303fc33ff
noncomputable def c2752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c2752trl c2752trr
noncomputable def c2752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2752tl c2752tr
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 5 3 2 0xfcc3300), c2752t⟩
theorem c2752tll_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752tll.values = true := by
  decide +kernel
theorem c2752tlr_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752tlr.values = true := by
  decide +kernel
theorem c2752tl_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2752tll c2752tlr (by decide +kernel) c2752tll_closed c2752tlr_closed
theorem c2752trl_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752trl.values = true := by
  decide +kernel
theorem c2752trr_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752trr.values = true := by
  decide +kernel
theorem c2752tr_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c2752trl c2752trr (by decide +kernel) c2752trl_closed c2752trr_closed
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2752tl c2752tr (by decide +kernel) c2752tl_closed c2752tr_closed
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 22793589217
noncomputable def c2753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff73032303f4c3fd03ff433f103fc4c031000c00ff0003c7c03d
noncomputable def c2753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff03ffc3fce03fccc0ff0c038f0ce0cfc80ff20ffc833ce
noncomputable def c2753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2753tl c2753tr
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2753t⟩
theorem c2753tl_closed : every (GhostNGram.checkLocal c2753M c2753S 2) c2753tl.values = true := by
  decide +kernel
theorem c2753tr_closed : every (GhostNGram.checkLocal c2753M c2753S 2) c2753tr.values = true := by
  decide +kernel
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 2) c2753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2753tl c2753tr (by decide +kernel) c2753tl_closed c2753tr_closed
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 23113445237
noncomputable def c2754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb03103c70f1c3303cc00c000c03333cc
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0f0f3c3cfc8ff23038fc3
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2754t⟩
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 23113445297
noncomputable def c2755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80f1c3c4c320f333cc00c00ccc333031
noncomputable def c2755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc03f03ff0ff0f0f3c3cfc8ff23038fc3
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2755t⟩
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tl.values = true := by
  decide +kernel
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tr.values = true := by
  decide +kernel
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 23113445357
noncomputable def c2756t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303fc0fff0c0380ff20ffc80fc3cc0c80f31003c40fcc000c003cc300c433f2
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2756t⟩
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756t.values = true := by
  decide +kernel
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 23113445377
noncomputable def c2757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf32030cb3c32000c8cf31003c73032300c403cc03f300c0c000c0000c03c30cc31
noncomputable def c2757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff303fc0cc303f0cccff0f03b3ff20c0380ff20cfcb33f20ffc800c3
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2757t⟩
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757tl.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757tr.values = true := by
  decide +kernel
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 23113445577
noncomputable def c2758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f1c3c4c320ff33fc00c00fcc3f3031
noncomputable def c2758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c33fc8c0e0f0cfc3
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2758t⟩
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tl.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tr.values = true := by
  decide +kernel
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 23113445597
noncomputable def c2759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f1c3c4c320ff33fc00c00fcc3f3031
noncomputable def c2759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c33fc8c0e0f0cfc3
noncomputable def c2759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2759tl c2759tr
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2759t⟩
theorem c2759tl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tl.values = true := by
  decide +kernel
theorem c2759tr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tr.values = true := by
  decide +kernel
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2759tl c2759tr (by decide +kernel) c2759tl_closed c2759tr_closed
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 23177493217
noncomputable def c2760tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31330c4c331cfcc00f300fcc0c0310ccc33c3000cc33030000c030300f0c33330
noncomputable def c2760tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cd3333403cd30334cf0d003340ccd33034cff130034ccf1303c40cf130fc4c30d
noncomputable def c2760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2760tll c2760tlr
noncomputable def c2760trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0e0c03b300e0ffcb33f203fcb3ff2cf3cb3f32cc3cb3c3233f373032cccc833f2
noncomputable def c2760trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff333fc0fc3303fcc3ffccf3b30cecf3383f0e0cc3b330ecfc3b3fce
noncomputable def c2760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c2760trl c2760trr
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2760t⟩
theorem c2760tll_closed : every (GhostNGram.checkLocal c2760M c2760S 2) c2760tll.values = true := by
  decide +kernel
theorem c2760tlr_closed : every (GhostNGram.checkLocal c2760M c2760S 2) c2760tlr.values = true := by
  decide +kernel
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 2) c2760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2760tll c2760tlr (by decide +kernel) c2760tll_closed c2760tlr_closed
theorem c2760trl_closed : every (GhostNGram.checkLocal c2760M c2760S 2) c2760trl.values = true := by
  decide +kernel
theorem c2760trr_closed : every (GhostNGram.checkLocal c2760M c2760S 2) c2760trr.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 2) c2760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c2760trl c2760trr (by decide +kernel) c2760trl_closed c2760trr_closed
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 2) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 23177573217
noncomputable def c2761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff40ff1303f403fd0ffc0c031000c033f003fc000f1
noncomputable def c2761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc3fce03f0cc0ff03fc8300e33ff730320cfc833ce
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2761t⟩
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tl.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tr.values = true := by
  decide +kernel
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 23241493217
noncomputable def c2762tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4c33133cc4c0310fcc33f30330c7333000cc033300f0c000300c0c33030cf0c00f30
noncomputable def c2762tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd00f34c3cd0333400cd30334cccd30c34c00d33034c3f1033c4ccf133fc4cf0d
noncomputable def c2762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2762tll c2762tlr
noncomputable def c2762trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c0ecc0383c0ecffc80ff20ffc8300e0cfcb30f2cf3cb3332cc0cb3c32cfccb33f2
noncomputable def c2762trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff303ff3fce03f0cccffccf3b3cce00f3b3f0eccc383f0ecc3380fce
noncomputable def c2762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2762trl c2762trr
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2762t⟩
theorem c2762tll_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tll.values = true := by
  decide +kernel
theorem c2762tlr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tlr.values = true := by
  decide +kernel
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2762tll c2762tlr (by decide +kernel) c2762tll_closed c2762tlr_closed
theorem c2762trl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trl.values = true := by
  decide +kernel
theorem c2762trr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trr.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2762trl c2762trr (by decide +kernel) c2762trl_closed c2762trr_closed
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 23241573217
noncomputable def c2763tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff4c3fd03fc400fd303f43ff0300c433f0000c003f003fc000f1
noncomputable def c2763tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303fc0fff03f383fce03f0c300e00f3833f233ff7303203fc833ce
noncomputable def c2763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2763tl c2763tr
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2763t⟩
theorem c2763tl_closed : every (GhostNGram.checkLocal c2763M c2763S 2) c2763tl.values = true := by
  decide +kernel
theorem c2763tr_closed : every (GhostNGram.checkLocal c2763M c2763S 2) c2763tr.values = true := by
  decide +kernel
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 2) c2763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2763tl c2763tr (by decide +kernel) c2763tl_closed c2763tr_closed
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 23305445217
noncomputable def c2764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcfc30f0f3c303fcff20fcb3f2c3c4030c0c40f130c8c0e
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2764t⟩
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  decide +kernel
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 23433461217
noncomputable def c2765tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x91a9000006876372400001a1d0000000031405a91a00000501724680000140400001c80c50154c8d15d87dc0e2a345761f7014c8d15d87dc246a4457613680000000000c000000447203008dc9115d84da0014c00000501
noncomputable def c2765tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x28e29761f3a34c38a5d87ce8d54c3915d829f4e28e45760a7d14c3915d829f6372400745a856953074578d84a38a1d15e36130e2874578d84c8dc0001e4457246800079114a8dc0001e4453237074619115c54c1d15e361
noncomputable def c2765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1428161684257) c2765tll c2765tlr
noncomputable def c2765trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1401d184ca469545760c4e0001511c830380000461447020001400003038532346145c1e14c1400001c08a8dc5d84d5913237176135645a91a5d84d59169531761f3a35c54c5d87ce8d7246976135646468500000702
noncomputable def c2765trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xa8dc1d15d893323707457624da91a1d15d893724680007445c00001d185117724687457624c00008511c803005300007445e46a40074576a38a8c01d17179532300745c5e8dc9001d15da9a91a0001d117
noncomputable def c2765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 623514452626510) c2765trl c2765trr
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1427498323597) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x74614576074574614401d14472214470001c0000), (unpackWindows 21 3 6 0x2372491a91532314c8ce2a332370a8dc72469a91a8dc56469554c38530e38a39c54c69530014c30e28a38a000140000), c2765t⟩
theorem c2765tll_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tll.values = true := by
  decide +kernel
theorem c2765tlr_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tlr.values = true := by
  decide +kernel
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1428161684257) c2765tll c2765tlr (by decide +kernel) c2765tll_closed c2765tlr_closed
theorem c2765trl_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765trl.values = true := by
  decide +kernel
theorem c2765trr_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765trr.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 623514452626510) c2765trl c2765trr (by decide +kernel) c2765trl_closed c2765trr_closed
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1427498323597) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 23433469217
noncomputable def c2766tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000740ca0794e3f32bd001540000a069ca000028162b6fccaf422adbf32bd0000000006000003ce81802ab6fccaf4374e3f32bd0
noncomputable def c2766tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29ca66578f12a8a0000e094c5665766da455995d9b55ba66578f1531477e77269151df9dc956e8001f8f69ca0007e3d56e877e78f4055665766d
noncomputable def c2766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22923869601) c2766tll c2766tlr
noncomputable def c2766trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa63f3255e6298fcc957800280efcaadd3803bf34b94e00efcd2dd38000287b94e0000a1e0000fcbce08002800050e000af3a1438aadbf2fa1e
noncomputable def c2766trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15ba1df9973a72877e65cc0550007797a728001de5c0001df97978ab603be99b74e00efa66dd22fcc957b948bf3255e62b603be99800065e7403
noncomputable def c2766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381088761182) c2766trl c2766trr
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3934861132674) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3bf2fcc9f9780ef79d1979c0038000), (unpackWindows 17 3 5 0x729cdd39156d8ad955ba728add3948ee918a98c530aa6522a531402a80028000), c2766t⟩
theorem c2766tll_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tll.values = true := by
  decide +kernel
theorem c2766tlr_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tlr.values = true := by
  decide +kernel
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22923869601) c2766tll c2766tlr (by decide +kernel) c2766tll_closed c2766tlr_closed
theorem c2766trl_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766trl.values = true := by
  decide +kernel
theorem c2766trr_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766trr.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381088761182) c2766trl c2766trr (by decide +kernel) c2766trl_closed c2766trr_closed
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3934861132674) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 23433493217
noncomputable def c2767tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31330c4c331cfcc00f300fcc0c0310ccc33c3000cc33030000c030300f0c33330
noncomputable def c2767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33334c3cd30334cf0d003340ccd33034cff130034ccf1303c40cf130fc4c30d
noncomputable def c2767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2767tll c2767tlr
noncomputable def c2767trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0383c0ecffc80ff20ffc8300e0cfcb30f2cf3cb3332cc0cb3c32cfccb33f2
noncomputable def c2767trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff333fc0fc3303fcc3ffccf3b30cecf3383f0e0cc3b330ecfc3b3fce
noncomputable def c2767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c2767trl c2767trr
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2767t⟩
theorem c2767tll_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tll.values = true := by
  decide +kernel
theorem c2767tlr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tlr.values = true := by
  decide +kernel
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2767tll c2767tlr (by decide +kernel) c2767tll_closed c2767tlr_closed
theorem c2767trl_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767trl.values = true := by
  decide +kernel
theorem c2767trr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767trr.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c2767trl c2767trr (by decide +kernel) c2767trl_closed c2767trr_closed
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 23433501217
noncomputable def c2768tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1cfcc400f133cc7333103cc43f3130cc7303100cc4c031000c00f300c0c43331
noncomputable def c2768tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c830f233f340fcdc3f373032c0f34c0cd00f3400cd33fc4c00dc0334c3cd
noncomputable def c2768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2768tll c2768tlr
noncomputable def c2768trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3b33cecc338300e0fc3803cecffc80ff20ffcb33f23c3c833f23cfc8fff2
noncomputable def c2768trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff3fff03ffc33ffccffccfff00ffc30ffcc3fc0fc333f3b3fce303fcc3ff
noncomputable def c2768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c2768trl c2768trr
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2768t⟩
theorem c2768tll_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tll.values = true := by
  decide +kernel
theorem c2768tlr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tlr.values = true := by
  decide +kernel
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2768tll c2768tlr (by decide +kernel) c2768tll_closed c2768tlr_closed
theorem c2768trl_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768trl.values = true := by
  decide +kernel
theorem c2768trr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768trr.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c2768trl c2768trr (by decide +kernel) c2768trl_closed c2768trr_closed
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 23433509217
noncomputable def c2769tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30034cc0d30fc40cf1333c4cff1003c4c33133cc4c031000c00f30330c4c0f1
noncomputable def c2769tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f32cfcc833320f0cb3c32cccc8cfcd0c0c8cccd33c34c0cd30f373032
noncomputable def c2769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c2769tll c2769tlr
noncomputable def c2769trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330eccc383c0e0c03b300ecf0380ff20ffc833f2cf3c803f2ccfcb3ff2
noncomputable def c2769trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffcccff303fc0cff30fff3fce03f0f3ccecfc3b30ceccf3800ff
noncomputable def c2769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2769trl c2769trr
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2769t⟩
theorem c2769tll_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tll.values = true := by
  decide +kernel
theorem c2769tlr_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tlr.values = true := by
  decide +kernel
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c2769tll c2769tlr (by decide +kernel) c2769tll_closed c2769tlr_closed
theorem c2769trl_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769trl.values = true := by
  decide +kernel
theorem c2769trr_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769trr.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2769trl c2769trr (by decide +kernel) c2769trl_closed c2769trr_closed
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 23433541217
noncomputable def c2770tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbcb203b63565988007cb555e476d72d63970007cb50155569ee85d970007cb5965c001f2d72ec800089d0000000ca040001d0328176620000a0400000001800000d3a060005500002818e620000a0731c800089d
noncomputable def c2770tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1db56978e62001da5e59880076970154001da5ef2c80ed7460001569d00dd988007697cbb203b5d18aabb6ad91e000a03b6aa8002800050ecc4a0000e0800036ad382000ad3a143b31c80ed746
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x76d5b5680ed69d1569c0038000), (unpackWindows 14 3 5 0x2f2ce639cbb2555d5794b318e62ecc6597472e765c02a80028000), c2770t⟩
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tl.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tr.values = true := by
  decide +kernel
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 23433549217
noncomputable def c2771tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330320cfc8c3fd300f4c0fd33ff40cf130fc4c031000c00f30003c4cff1
noncomputable def c2771tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc0fc3ccf3b3fce303ff300e0fc3b3ff203fc83ff20c03b30ce
noncomputable def c2771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2771tl c2771tr
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2771t⟩
theorem c2771tl_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tl.values = true := by
  decide +kernel
theorem c2771tr_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tr.values = true := by
  decide +kernel
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2771tl c2771tr (by decide +kernel) c2771tl_closed c2771tr_closed
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 23433573217
noncomputable def c2772tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc00ff00ffc330f0000c00f300c3c033f0
noncomputable def c2772tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd300f4c0fd00ff40ff1003c40cf130fc4cff1
noncomputable def c2772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2772tll c2772tlr
noncomputable def c2772trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0e0ffcb3ff20c03b33f233ff730320cfc80ff2
noncomputable def c2772trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff03fff3fce0cf3b33ce0ff380fc3
noncomputable def c2772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2772trl c2772trr
noncomputable def c2772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2772tl c2772tr
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2772t⟩
theorem c2772tll_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tll.values = true := by
  decide +kernel
theorem c2772tlr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tlr.values = true := by
  decide +kernel
theorem c2772tl_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2772tll c2772tlr (by decide +kernel) c2772tll_closed c2772tlr_closed
theorem c2772trl_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772trl.values = true := by
  decide +kernel
theorem c2772trr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772trr.values = true := by
  decide +kernel
theorem c2772tr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2772trl c2772trr (by decide +kernel) c2772trl_closed c2772trr_closed
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2772tl c2772tr (by decide +kernel) c2772tl_closed c2772tr_closed
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 23433581217
noncomputable def c2773tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f10c3c730f13c3c7c031000c00f30300c400f1
noncomputable def c2773tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc40ff133fc4f3f130fc433f1ccfc7f3f1
noncomputable def c2773tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2773tlll c2773tllr
noncomputable def c2773tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff4c0fdf03f4c03dcffc4fff1fffc7c03d
noncomputable def c2773tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcbcffdcc0cb0ffd30ff7c3fd03ff4cffd
noncomputable def c2773tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c2773tlrl c2773tlrr
noncomputable def c2773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2773tll c2773tlr
noncomputable def c2773trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038fff2fffc83ff23cfcbf3f203fcb3ff2
noncomputable def c2773trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3833ceccf38f0cefc0383f0ecc33bf0ce
noncomputable def c2773trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c2773trll c2773trlr
noncomputable def c2773trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0cffcefff383fce03f38cfcef3f3b3fce
noncomputable def c2773trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffff3fff3ffffcffff03fc0fff33ffc3fff
noncomputable def c2773trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c2773trrl c2773trrr
noncomputable def c2773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c2773trl c2773trr
noncomputable def c2773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2773tl c2773tr
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c2773t⟩
theorem c2773tlll_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tlll.values = true := by
  decide +kernel
theorem c2773tllr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tllr.values = true := by
  decide +kernel
theorem c2773tll_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2773tlll c2773tllr (by decide +kernel) c2773tlll_closed c2773tllr_closed
theorem c2773tlrl_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tlrl.values = true := by
  decide +kernel
theorem c2773tlrr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tlrr.values = true := by
  decide +kernel
theorem c2773tlr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c2773tlrl c2773tlrr (by decide +kernel) c2773tlrl_closed c2773tlrr_closed
theorem c2773tl_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2773tll c2773tlr (by decide +kernel) c2773tll_closed c2773tlr_closed
theorem c2773trll_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773trll.values = true := by
  decide +kernel
theorem c2773trlr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773trlr.values = true := by
  decide +kernel
theorem c2773trl_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c2773trll c2773trlr (by decide +kernel) c2773trll_closed c2773trlr_closed
theorem c2773trrl_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773trrl.values = true := by
  decide +kernel
theorem c2773trrr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773trrr.values = true := by
  decide +kernel
theorem c2773trr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c2773trrl c2773trrr (by decide +kernel) c2773trrl_closed c2773trrr_closed
theorem c2773tr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c2773trl c2773trr (by decide +kernel) c2773trl_closed c2773trr_closed
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2773tl c2773tr (by decide +kernel) c2773tl_closed c2773tr_closed
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 23433589217
noncomputable def c2774tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f20c3cb30f233ff4c0fd30ff7303233fc40cf130fc4c031000c00f30003c4c03d
noncomputable def c2774tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00ffc0fc3303fcc3ffccf383f0ecc33b3ff203fc83ff20c03b3fce
noncomputable def c2774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2774tl c2774tr
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2774t⟩
theorem c2774tl_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774tl.values = true := by
  decide +kernel
theorem c2774tr_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774tr.values = true := by
  decide +kernel
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2774tl c2774tr (by decide +kernel) c2774tl_closed c2774tr_closed
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 23497445217
noncomputable def c2775t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303fc0fff0ffc8300e03f0f30320cfc80f31000c0c031003c40ff2
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2775t⟩
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775t.values = true := by
  decide +kernel
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 23561445217
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0ff03ffc0cc303fc8300e03f0c033203cc800f1000c0c031cc0c833f2
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 23625445217
noncomputable def c2777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f203fcb3c32cfcc833f233cc400f1000c0c031330c73032
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffc0fc3303fcccff0000c0c03cffc8300e0f0380f03
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2777t⟩
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 2) c2777tl.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 2) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 2) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 23753445237
noncomputable def c2778tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26879df13131a1e77c4cc4633bce8f2988cef3a3ca628001f130098cef3a3c4c633bce8f314c0000a1c0000000060298a000018000133bce872318cef3a3c
noncomputable def c2778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6a8a0000e080004ef33828d30000db4714c00036d12a8a0000e0b0d500002810000000ca0634c00f3a5cc46879df13134c00f3a5c01540000a0534c00036d1
noncomputable def c2778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412192955468) c2778tll c2778tlr
noncomputable def c2778trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc354001e65c0001e77997a6293bcdf880005e674830154001e65d31a4ef37e28c693bcdf8a98680f3baaa61a000143800280f3baa02693bcdf8b11a4ef37e2
noncomputable def c2778trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x234c5e6f8d3c53179be34f118de6f8d3a62379be34d34c5e6f8d3026379be34d318de6f8d38d3079de6df14c1e779b7001379be34e318de6f8d3
noncomputable def c2778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1326103099831) c2778trl c2778trr
noncomputable def c2778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c2778tl c2778tr
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1e779de603cc0038000), (unpackWindows 19 3 5 0x18a6234c2698a62988d231a263402694c47118c6314c6204c6986e1aa015400240028000), c2778t⟩
theorem c2778tll_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tll.values = true := by
  decide +kernel
theorem c2778tlr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlr.values = true := by
  decide +kernel
theorem c2778tl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412192955468) c2778tll c2778tlr (by decide +kernel) c2778tll_closed c2778tlr_closed
theorem c2778trl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trl.values = true := by
  decide +kernel
theorem c2778trr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trr.values = true := by
  decide +kernel
theorem c2778tr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1326103099831) c2778trl c2778trr (by decide +kernel) c2778trl_closed c2778trr_closed
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c2778tl c2778tr (by decide +kernel) c2778tl_closed c2778tr_closed
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 23753445297
noncomputable def c2779t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff03fcc3ff20c038c0ff0cfc800f1cc0c83fcc000c033cc300c40ff2
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2779t⟩
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779t.values = true := by
  decide +kernel
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 23753445337
noncomputable def c2780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0cb3f3233cc400f1cc0c83fcc300c40f0c000c00c300cf30cc31
noncomputable def c2780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffc0ff3303fcccffcffc8300eccfc80ff20ffc83c0e
noncomputable def c2780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2780tl c2780tr
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2780t⟩
theorem c2780tl_closed : every (GhostNGram.checkLocal c2780M c2780S 2) c2780tl.values = true := by
  decide +kernel
theorem c2780tr_closed : every (GhostNGram.checkLocal c2780M c2780S 2) c2780tr.values = true := by
  decide +kernel
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 2) c2780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2780tl c2780tr (by decide +kernel) c2780tl_closed c2780tr_closed
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 23753445397
noncomputable def c2781tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf2300c400f1cc0c833cc000c030cc0f3303fcc
noncomputable def c2781tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0f3f303fc0ff303fc8300e00fcc033f
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2781t⟩
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tl.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tr.values = true := by
  decide +kernel
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 23753445597
noncomputable def c2782t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303fc0fff03fc8300e03fcc00f1cc0c83ffc000c033fc300c433f2
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2782t⟩
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782t.values = true := by
  decide +kernel
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 23881493217
noncomputable def c2783tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf130cc4cf31300c43f30cfcc0cc310ccc33c3000cc33030000c030300f0c33330
noncomputable def c2783tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f34cfcd0333400cd30334cccd30c34c00d33034c3f1033c4ccf133fc4cf0d
noncomputable def c2783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2783tll c2783tlr
noncomputable def c2783trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330e0f03b3c0e0c0383ff2cffcb300eccfcb3cf20cfcb3f32cf0cb3332cc3c80ff2
noncomputable def c2783trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff333fc0ff3303fcc3ff0ff3833ceccf3b30ce0fc3b3f0ecf33b3fce
noncomputable def c2783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2783trl c2783trr
noncomputable def c2783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2783tl c2783tr
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2783t⟩
theorem c2783tll_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tll.values = true := by
  decide +kernel
theorem c2783tlr_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tlr.values = true := by
  decide +kernel
theorem c2783tl_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2783tll c2783tlr (by decide +kernel) c2783tll_closed c2783tlr_closed
theorem c2783trl_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783trl.values = true := by
  decide +kernel
theorem c2783trr_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783trr.values = true := by
  decide +kernel
theorem c2783tr_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2783trl c2783trr (by decide +kernel) c2783trl_closed c2783trr_closed
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2783tl c2783tr (by decide +kernel) c2783tl_closed c2783tr_closed
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 23881573217
noncomputable def c2784tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f4c3fd0ffc0c031000c033f003fc000f1
noncomputable def c2784tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0ff380ff3303fc300ecc0c833f203fc833ce
noncomputable def c2784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2784tl c2784tr
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2784t⟩
theorem c2784tl_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784tl.values = true := by
  decide +kernel
theorem c2784tr_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784tr.values = true := by
  decide +kernel
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2784tl c2784tr (by decide +kernel) c2784tl_closed c2784tr_closed
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 23945493217
noncomputable def c2785tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4c33133cc4c0310fcc33f30330c7333000cc033300f0c000300c0c33030cf0c00f30
noncomputable def c2785tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd00f34c3cd0333400cd30334cccd30c34c00d33034c3f1033c4ccf133fc4cf0d
noncomputable def c2785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2785tll c2785tlr
noncomputable def c2785trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc383c0ecf038300e0ffcb3ff2cc03b33f2cf3c833f2cfccb3032cf0cb3332cc3c80ff2
noncomputable def c2785trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff03ffccfff30ffcc0ff333fc33ffcff3b33ce03f3b30ce0fc3b3f0ecf3380ff3
noncomputable def c2785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2785trl c2785trr
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2785t⟩
theorem c2785tll_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785tll.values = true := by
  decide +kernel
theorem c2785tlr_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785tlr.values = true := by
  decide +kernel
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2785tll c2785tlr (by decide +kernel) c2785tll_closed c2785tlr_closed
theorem c2785trl_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785trl.values = true := by
  decide +kernel
theorem c2785trr_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785trr.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2785trl c2785trr (by decide +kernel) c2785trl_closed c2785trr_closed
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 23945573217
noncomputable def c2786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffd303f403fd30ff4c031003c40ff0000c033f00ffc00ff1
noncomputable def c2786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc0ff3303fc33ff0cf380fce0cfc80ff20c0383fce
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2786t⟩
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tl.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tr.values = true := by
  decide +kernel
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2787M : Machine 4 := unpackMachine4 24073461217
noncomputable def c2787tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d23281d5b80002c740550000281b72c0000a0400000032818ab4d9d5f6356e36757d80000000060000034e91802ab4d9d5f6396e36757d8
noncomputable def c2787tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1553abe3a55151db3d55b45476cf55756e00edb65b72c001f8d55ab1db9e352ab4dcb6c7405565a7d2556ac001f8d62ad00edb4d
noncomputable def c2787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3946538076957) c2787tll c2787tlr
noncomputable def c2787trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aa2d9d54f8002800050e000ad3a543800280edcaa2a8a0000e0b9628000382b4553abe3a55ab4eaf8f1b72d3abe3c4000372d382
noncomputable def c2787trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb72c76cebcedcb0007697000076e5a5d5ab1db3af3e5b803b676800065a7483d5a2d9d54fb968b67553ed5b803b67680550007697
noncomputable def c2787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381750687038) c2787trl c2787trr
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1448828664041) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1db96cea76cdb9680ed69d3969c0038000), (unpackWindows 15 3 5 0x1cb7356e455a2ab56e595ab72d1d5a31544aa8da2a545402a80028000), c2787t⟩
theorem c2787tll_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787tll.values = true := by
  decide +kernel
theorem c2787tlr_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787tlr.values = true := by
  decide +kernel
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3946538076957) c2787tll c2787tlr (by decide +kernel) c2787tll_closed c2787tlr_closed
theorem c2787trl_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787trl.values = true := by
  decide +kernel
theorem c2787trr_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787trr.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381750687038) c2787trl c2787trr (by decide +kernel) c2787trl_closed c2787trr_closed
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 2) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1448828664041) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 24073469217
noncomputable def c2788tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d232810155769f094055000028196a40000a0400000032817ab0dbc6b2312d36f1ac80000000060000034e91802ab0dbc6b2352d36f1ac8
noncomputable def c2788tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8a0000e0a4f55e357e1562578d5fa65a95e357e993d476df1140555e357e196a4001f4d55891db7d3553d476df1154f55e357e1
noncomputable def c2788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479884700981) c2788tll c2788tlr
noncomputable def c2788trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a9edbc555800280edbaac4b403b6f2b52d00edbcac4b4000247b52d000091e0000dbb4e08002800050e000ad3a5438aac36ed91e
noncomputable def c2788trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x96a476de3ae5a90007697000076dda5d5891db78ebc4b403b65780005da7483c49edbc555b527b6f15567ab003b65780550007697
noncomputable def c2788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2106604852566) c2788trl c2788trr
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3651393291138) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3b6edbc5b7680ed69d3769c0038000), (unpackWindows 15 3 5 0x1a96b12d3d582ab12d495896a4fc49ef53caa7c9ea53d402a80028000), c2788t⟩
theorem c2788tll_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tll.values = true := by
  decide +kernel
theorem c2788tlr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tlr.values = true := by
  decide +kernel
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479884700981) c2788tll c2788tlr (by decide +kernel) c2788tll_closed c2788tlr_closed
theorem c2788trl_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788trl.values = true := by
  decide +kernel
theorem c2788trr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788trr.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2106604852566) c2788trl c2788trr (by decide +kernel) c2788trl_closed c2788trr_closed
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 2) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3651393291138) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 24073493217
noncomputable def c2789tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31330c4c33103fc03f30cfcc0c0310ccc33c3000cc33030000c030300f0c33330
noncomputable def c2789tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cd03334cccd00334c30d33c34c0cd300340ff133fc4ccf1303c40cf130fc4cc0d
noncomputable def c2789tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2789tll c2789tlr
noncomputable def c2789trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c0ecc0383c0ecffc80ff20ffc8300e0cfcb30f2cf3cb3332cc0cb3c32cfccb33f2
noncomputable def c2789trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff303ff3fce03fccccffccf3b3cce0cf3b3f0eccc383f0ecc3383fce
noncomputable def c2789tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2789trl c2789trr
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2789t⟩
theorem c2789tll_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tll.values = true := by
  decide +kernel
theorem c2789tlr_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tlr.values = true := by
  decide +kernel
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2789tll c2789tlr (by decide +kernel) c2789tll_closed c2789tlr_closed
theorem c2789trl_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789trl.values = true := by
  decide +kernel
theorem c2789trr_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789trr.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2789trl c2789trr (by decide +kernel) c2789trl_closed c2789trr_closed
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 2) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 24073501217
noncomputable def c2790tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f37303230f34c0cd00f340fcd003c40f310fcc4c031000c00ff00ccc40ff1
noncomputable def c2790tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc3fff303fc3fce03fcc33ff0cf38fff20c0380ff20cfc8f3f20ffc80fce
noncomputable def c2790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2790tl c2790tr
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2790t⟩
theorem c2790tl_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790tl.values = true := by
  decide +kernel
theorem c2790tr_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790tr.values = true := by
  decide +kernel
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 2) c2790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2790tl c2790tr (by decide +kernel) c2790tl_closed c2790tr_closed
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 24073509217
noncomputable def c2791tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330320ccc8cccd30f34cfcd003c40ff1000c00ff0300c4c0cd
noncomputable def c2791tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0ff3303fc0cff0c03833ce00fc833f203fc83fce
noncomputable def c2791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c2791tl c2791tr
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2791t⟩
theorem c2791tl_closed : every (GhostNGram.checkLocal c2791M c2791S 2) c2791tl.values = true := by
  decide +kernel
theorem c2791tr_closed : every (GhostNGram.checkLocal c2791M c2791S 2) c2791tr.values = true := by
  decide +kernel
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 2) c2791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c2791tl c2791tr (by decide +kernel) c2791tl_closed c2791tr_closed
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 24073541217
noncomputable def c2792tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15589db3bb58ddc001eed63788007bb50155369ea96f1b800089d2aaad9b6275d770007bb50000748ca0637880002810000000ca0405500002810000000060000034e918075e20000a06eeb800089d
noncomputable def c2792tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8de2001da5c0001db36970154001da5ef1b80ed7460001369d20dd788007697bbae03b5d18002b4e950e000a03b66a8000366d3822a8a0000e0af128000382000a000143ab1b80ed746
noncomputable def c2792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962320447693) c2792tl c2792tr
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x76cdb3680ed69d3369c0038000), (unpackWindows 12 3 5 0xbc6f58deeeb95558de2ebc5558c6ee75dc02a80028000), c2792t⟩
theorem c2792tl_closed : every (GhostNGram.checkLocal c2792M c2792S 2) c2792tl.values = true := by
  decide +kernel
theorem c2792tr_closed : every (GhostNGram.checkLocal c2792M c2792S 2) c2792tr.values = true := by
  decide +kernel
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 2) c2792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962320447693) c2792tl c2792tr (by decide +kernel) c2792tl_closed c2792tr_closed
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 24073549217
noncomputable def c2793tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f203fcb303230ff4cffd0cfc80ff1300f4c031000c00ff0003c4c0fd
noncomputable def c2793tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfffcff380ff3303fc33ceccf3b300ecffc8300ecc3383fce
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2793t⟩
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793tl.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793tr.values = true := by
  decide +kernel
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 2) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 24073573217
noncomputable def c2794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f4c3fd0ffc0c031000c033f003fc000f1
noncomputable def c2794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0ff380ff3303fc300ecc0c833f203fc833ce
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2794t⟩
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794tl.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794tr.values = true := by
  decide +kernel
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 24073581217
noncomputable def c2795tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f103fc7f0f10cfc4f3f1f00c400f1000c00ff0300c4f0f1
noncomputable def c2795tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffdf3ff4c3fdf0ff40ffd303f7c0fd3ffc7fff1f00f403fd
noncomputable def c2795tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2795tll c2795tlr
noncomputable def c2795trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cefcf38f0cefc33833ce03fc8300e0cfc8f3f2fcfcbf00e
noncomputable def c2795trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff03fccc0ff0ff38ffcefff3bc0ff
noncomputable def c2795tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c2795trl c2795trr
noncomputable def c2795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2795tl c2795tr
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2795t⟩
theorem c2795tll_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tll.values = true := by
  decide +kernel
theorem c2795tlr_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tlr.values = true := by
  decide +kernel
theorem c2795tl_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2795tll c2795tlr (by decide +kernel) c2795tll_closed c2795tlr_closed
theorem c2795trl_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795trl.values = true := by
  decide +kernel
theorem c2795trr_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795trr.values = true := by
  decide +kernel
theorem c2795tr_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c2795trl c2795trr (by decide +kernel) c2795trl_closed c2795trr_closed
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 2) c2795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2795tl c2795tr (by decide +kernel) c2795tl_closed c2795tr_closed
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 24073589217
noncomputable def c2796tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33032303f4c3fd33ff400f1000c00ff0300c40ff1
noncomputable def c2796tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0ff3303fc33ce03fc83ff20c0383fce
noncomputable def c2796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2796tl c2796tr
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2796t⟩
theorem c2796tl_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tl.values = true := by
  decide +kernel
theorem c2796tr_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796tr.values = true := by
  decide +kernel
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 2) c2796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2796tl c2796tr (by decide +kernel) c2796tl_closed c2796tr_closed
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 24137493217
noncomputable def c2797tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf130cc4cf31300c43f30cfcc0cc310ccc33c3000cc33030000c030300f0c33330
noncomputable def c2797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd33334c3cd30334cf0d003340ccd33034cff130034c3f1033c4ccf103fc4c30d
noncomputable def c2797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2797tll c2797tlr
noncomputable def c2797trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330e0f03b3c0e0c0383ff2cffcb300eccfcb3cf20cfcb3f32cf0cb3332cc3c80ff2
noncomputable def c2797trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff333fc0ff3303fcc3ff0ff3833ceccf3b30ce0fc3b3f0ecf33b3fce
noncomputable def c2797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2797trl c2797trr
noncomputable def c2797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2797tl c2797tr
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2797t⟩
theorem c2797tll_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tll.values = true := by
  decide +kernel
theorem c2797tlr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tlr.values = true := by
  decide +kernel
theorem c2797tl_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2797tll c2797tlr (by decide +kernel) c2797tll_closed c2797tlr_closed
theorem c2797trl_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797trl.values = true := by
  decide +kernel
theorem c2797trr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797trr.values = true := by
  decide +kernel
theorem c2797tr_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2797trl c2797trr (by decide +kernel) c2797trl_closed c2797trr_closed
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 2) c2797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2797tl c2797tr (by decide +kernel) c2797tl_closed c2797tr_closed
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 24137573217
noncomputable def c2798tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f4c3fd0ffc0c031000c033f003fc000f1
noncomputable def c2798tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0ff380ff3303fc300ecc0c833f203fc833ce
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2798t⟩
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tl.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798tr.values = true := by
  decide +kernel
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 2) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 24201445217
noncomputable def c2799t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc300e03fccc0ffcc0c833f2000c0c031003c40ff2
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2799t⟩
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799t.values = true := by
  decide +kernel
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 24265445217
noncomputable def c2800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcff30fcf3f303fcff20fcb3f2c3c4030c0c40f130c8c0e
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2800t⟩
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  decide +kernel
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 24393445237
noncomputable def c2801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0cc0e0f0cfc3c3c703103c40cc00c000cc330c32
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2801t⟩
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 1) c2801t.values = true := by
  decide +kernel
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 24393445277
noncomputable def c2802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff3f0c0ff0f0c00e303b3c3c3c703103c70cc00c00cc00c4c32
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2802t⟩
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  decide +kernel
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 24393445297
noncomputable def c2803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03c70f130cb0cc00c000c0333031
noncomputable def c2803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fc03f03ff3c3030f0c30f0cfc3
noncomputable def c2803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c2803tl c2803tr
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2803t⟩
theorem c2803tl_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tl.values = true := by
  decide +kernel
theorem c2803tr_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803tr.values = true := by
  decide +kernel
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c2803tl c2803tr (by decide +kernel) c2803tl_closed c2803tr_closed
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 24393445477
noncomputable def c2804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff3c330383c33f0c0f1c3c70fc00c00fcc0c4c32
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2804t⟩
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  decide +kernel
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 24393445497
noncomputable def c2805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f0c3c3cf0cc3f30c80f1c3c70fc00c00fcc0c4c0e
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2805t⟩
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  decide +kernel
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 24457493217
noncomputable def c2806tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334c0f1033c4ccf1cccc0c031000c003300ccc000f1
noncomputable def c2806tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ffccc3833c3ccf0f300e3333730320c038330e
noncomputable def c2806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2806tl c2806tr
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2806t⟩
theorem c2806tl_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tl.values = true := by
  decide +kernel
theorem c2806tr_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806tr.values = true := by
  decide +kernel
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 2) c2806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2806tl c2806tr (by decide +kernel) c2806tl_closed c2806tr_closed
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 24457573217
noncomputable def c2807tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400f103fc43ff0000c033f003fc0c031
noncomputable def c2807tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc3fce0cf0c300e03ff4cffdcc0c833ce
noncomputable def c2807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2807tl c2807tr
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2807t⟩
theorem c2807tl_closed : every (GhostNGram.checkLocal c2807M c2807S 2) c2807tl.values = true := by
  decide +kernel
theorem c2807tr_closed : every (GhostNGram.checkLocal c2807M c2807S 2) c2807tr.values = true := by
  decide +kernel
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 2) c2807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2807tl c2807tr (by decide +kernel) c2807tl_closed c2807tr_closed
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 24521453217
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0f0ce0f0cfc3303800d30c80f100c3031c3c40ce
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 24521493217
noncomputable def c2809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233c7cf100340f100c3030c0c70f1
noncomputable def c2809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0ffc303fc3c3f0380cec33b3c3
noncomputable def c2809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2809tl c2809tr
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2809t⟩
theorem c2809tl_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tl.values = true := by
  decide +kernel
theorem c2809tr_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809tr.values = true := by
  decide +kernel
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2809tl c2809tr (by decide +kernel) c2809tl_closed c2809tr_closed
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 24713445337
noncomputable def c2810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c3233cc400f1cc0c8c031000c00c3003c30cc31
noncomputable def c2810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff0ff0cc0ff333fc3c0eccfcb3ff20c03833c3
noncomputable def c2810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2810tl c2810tr
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2810t⟩
theorem c2810tl_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810tl.values = true := by
  decide +kernel
theorem c2810tr_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810tr.values = true := by
  decide +kernel
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 2) c2810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2810tl c2810tr (by decide +kernel) c2810tl_closed c2810tr_closed
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 24713445397
noncomputable def c2811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f32003c73032cf0c8cc31000c00f0c300c4cf31
noncomputable def c2811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff0ff0cc0ff333fc0c03cffc8300e0f03833c3
noncomputable def c2811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2811tl c2811tr
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2811t⟩
theorem c2811tl_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tl.values = true := by
  decide +kernel
theorem c2811tr_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811tr.values = true := by
  decide +kernel
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 2) c2811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2811tl c2811tr (by decide +kernel) c2811tl_closed c2811tr_closed
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 24713445497
noncomputable def c2812t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc300e0cf0c00f1000c00f3c300c73032
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2812t⟩
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 2) c2812t.values = true := by
  decide +kernel
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
noncomputable def c2813M : Machine 4 := unpackMachine4 24777493217
noncomputable def c2813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c32003c40f0dcc0c8cc31000c00c30300c4cf31
noncomputable def c2813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff0ff0cc0ff333fc3c0eccfcb3ff20c03833c3
noncomputable def c2813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2813tl c2813tr
noncomputable def c2813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2813t⟩
theorem c2813tl_closed : every (GhostNGram.checkLocal c2813M c2813S 2) c2813tl.values = true := by
  decide +kernel
theorem c2813tr_closed : every (GhostNGram.checkLocal c2813M c2813S 2) c2813tr.values = true := by
  decide +kernel
theorem c2813t_closed : every (GhostNGram.checkLocal c2813M c2813S 2) c2813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2813tl c2813tr (by decide +kernel) c2813tl_closed c2813tr_closed
noncomputable def c2813 : VerifiedNonhalting4 := ⟨c2813M,
  GhostNGram.check_neverHalts c2813M c2813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2813t_closed)⟩
noncomputable def c2814M : Machine 4 := unpackMachine4 24777573217
noncomputable def c2814tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf4cf3d03fc400f100fc4c03d0ffc033f003fc00cf0000c030f00f3c0c031
noncomputable def c2814tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c3303fc33ce0c3383cce0ff38cffdcc0c8c3fd333f403fd03ff4300e
noncomputable def c2814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2814tl c2814tr
noncomputable def c2814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2814t⟩
theorem c2814tl_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tl.values = true := by
  decide +kernel
theorem c2814tr_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814tr.values = true := by
  decide +kernel
theorem c2814t_closed : every (GhostNGram.checkLocal c2814M c2814S 2) c2814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2814tl c2814tr (by decide +kernel) c2814tl_closed c2814tr_closed
noncomputable def c2814 : VerifiedNonhalting4 := ⟨c2814M,
  GhostNGram.check_neverHalts c2814M c2814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2814t_closed)⟩
noncomputable def c2815M : Machine 4 := unpackMachine4 24841453217
noncomputable def c2815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d303c403f1c0fc400f1000c30030300c700f1
noncomputable def c2815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff0c33833c3ccf0f0f0e0c03b300e03c38cf0e
noncomputable def c2815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2815tl c2815tr
noncomputable def c2815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2815t⟩
theorem c2815tl_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tl.values = true := by
  decide +kernel
theorem c2815tr_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815tr.values = true := by
  decide +kernel
theorem c2815t_closed : every (GhostNGram.checkLocal c2815M c2815S 2) c2815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2815tl c2815tr (by decide +kernel) c2815tl_closed c2815tr_closed
noncomputable def c2815 : VerifiedNonhalting4 := ⟨c2815M,
  GhostNGram.check_neverHalts c2815M c2815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2815t_closed)⟩
noncomputable def c2816M : Machine 4 := unpackMachine4 24841493217
noncomputable def c2816tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x555528166f800024750cd8012af001500000a0400000032812dd12aaaac2f744aaaab0000000006000004aaaab001512aaaac00cd8012af0
noncomputable def c2816tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xba1803bf78511400008c9001803bf784a8600efde1015009562a4b7402558a9016f5556e84b7bd555ba1bdef5556e86f7402558a9
noncomputable def c2816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 760568737) c2816tll c2816tlr
noncomputable def c2816trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb741df8646bdd077e19180cd8007e3e4336001f8f80541df86468a220000e08002800040e2a1809555b6e86025556d2a0a0000e080001df8616
noncomputable def c2816trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4450001df1c00280efc232a2203bf08ee8880efc232a22004915ae888012456016f2aa9158b7bcaaa456bdef2aa91580540007797
noncomputable def c2816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749380694) c2816trl c2816trr
noncomputable def c2816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1613059437) c2816tl c2816tr
noncomputable def c2816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x12a801201df2aa80038000), (unpackWindows 16 3 5 0x4336066ef7b96f7016f7444a88dd0c2a180032f7416e8445002a00028000), c2816t⟩
theorem c2816tll_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tll.values = true := by
  decide +kernel
theorem c2816tlr_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tlr.values = true := by
  decide +kernel
theorem c2816tl_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 760568737) c2816tll c2816tlr (by decide +kernel) c2816tll_closed c2816tlr_closed
theorem c2816trl_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816trl.values = true := by
  decide +kernel
theorem c2816trr_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816trr.values = true := by
  decide +kernel
theorem c2816tr_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749380694) c2816trl c2816trr (by decide +kernel) c2816trl_closed c2816trr_closed
theorem c2816t_closed : every (GhostNGram.checkLocal c2816M c2816S 2) c2816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1613059437) c2816tl c2816tr (by decide +kernel) c2816tl_closed c2816tr_closed
noncomputable def c2816 : VerifiedNonhalting4 := ⟨c2816M,
  GhostNGram.check_neverHalts c2816M c2816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2816t_closed)⟩
noncomputable def c2817M : Machine 4 := unpackMachine4 24841573217
noncomputable def c2817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d303f400f100fc40ff103fc03ff0000c030f00cfc0c031
noncomputable def c2817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c3303fc30ce0cf383fcecc0c8300e30ff40ffd33ff40f0e
noncomputable def c2817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2817tl c2817tr
noncomputable def c2817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2817t⟩
theorem c2817tl_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817tl.values = true := by
  decide +kernel
theorem c2817tr_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817tr.values = true := by
  decide +kernel
theorem c2817t_closed : every (GhostNGram.checkLocal c2817M c2817S 2) c2817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2817tl c2817tr (by decide +kernel) c2817tl_closed c2817tr_closed
noncomputable def c2817 : VerifiedNonhalting4 := ⟨c2817M,
  GhostNGram.check_neverHalts c2817M c2817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2817t_closed)⟩
noncomputable def c2818M : Machine 4 := unpackMachine4 25033445237
noncomputable def c2818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffffcc0ffcfccc0e0fccff3c3c703103c4ccc00c300cf330c32
noncomputable def c2818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2818t⟩
theorem c2818t_closed : every (GhostNGram.checkLocal c2818M c2818S 1) c2818t.values = true := by
  decide +kernel
noncomputable def c2818 : VerifiedNonhalting4 := ⟨c2818M,
  GhostNGram.check_neverHalts c2818M c2818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2818t_closed)⟩
noncomputable def c2819M : Machine 4 := unpackMachine4 25033445277
noncomputable def c2819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ffff303ff3f330383f33fccc3203c70f100c40303333cccc0c700e
noncomputable def c2819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2819t⟩
theorem c2819t_closed : every (GhostNGram.checkLocal c2819M c2819S 1) c2819t.values = true := by
  decide +kernel
noncomputable def c2819 : VerifiedNonhalting4 := ⟨c2819M,
  GhostNGram.check_neverHalts c2819M c2819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2819t_closed)⟩
noncomputable def c2820M : Machine 4 := unpackMachine4 25033445337
noncomputable def c2820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c7303230cc4c031330c4cf313cf30f0cc3f330330c000c00c0c0fc30ffcc
noncomputable def c2820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff303fc33f30ffccccff0c03b33f2cffcb30f2ccccb3f32cf3c83c0e
noncomputable def c2820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2820tl c2820tr
noncomputable def c2820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2820t⟩
theorem c2820tl_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820tl.values = true := by
  decide +kernel
theorem c2820tr_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820tr.values = true := by
  decide +kernel
theorem c2820t_closed : every (GhostNGram.checkLocal c2820M c2820S 2) c2820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2820tl c2820tr (by decide +kernel) c2820tl_closed c2820tr_closed
noncomputable def c2820 : VerifiedNonhalting4 := ⟨c2820M,
  GhostNGram.check_neverHalts c2820M c2820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2820t_closed)⟩
noncomputable def c2821M : Machine 4 := unpackMachine4 25033445377
noncomputable def c2821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fcff303fc3f3cc38f0ecfccc0ec3c4c32c0c40303333ccc03c430e
noncomputable def c2821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2821t⟩
theorem c2821t_closed : every (GhostNGram.checkLocal c2821M c2821S 1) c2821t.values = true := by
  decide +kernel
noncomputable def c2821 : VerifiedNonhalting4 := ⟨c2821M,
  GhostNGram.check_neverHalts c2821M c2821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2821t_closed)⟩
noncomputable def c2822M : Machine 4 := unpackMachine4 25033445477
noncomputable def c2822t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffffcc0ffcfcfc0e0fccff330c80f1c3c7cfc00c0cfcc0c4c0e
noncomputable def c2822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2822t⟩
theorem c2822t_closed : every (GhostNGram.checkLocal c2822M c2822S 1) c2822t.values = true := by
  decide +kernel
noncomputable def c2822 : VerifiedNonhalting4 := ⟨c2822M,
  GhostNGram.check_neverHalts c2822M c2822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2822t_closed)⟩
noncomputable def c2823M : Machine 4 := unpackMachine4 25033445497
noncomputable def c2823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0fcc0f1c3c4c323ff3ffc00c0cfcf3f3031
noncomputable def c2823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ff3fcfff3f0fccff
noncomputable def c2823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2823tl c2823tr
noncomputable def c2823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2823t⟩
theorem c2823tl_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tl.values = true := by
  decide +kernel
theorem c2823tr_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823tr.values = true := by
  decide +kernel
theorem c2823t_closed : every (GhostNGram.checkLocal c2823M c2823S 1) c2823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2823tl c2823tr (by decide +kernel) c2823tl_closed c2823tr_closed
noncomputable def c2823 : VerifiedNonhalting4 := ⟨c2823M,
  GhostNGram.check_neverHalts c2823M c2823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2823t_closed)⟩
noncomputable def c2824M : Machine 4 := unpackMachine4 25161453217
noncomputable def c2824t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffffcc0ffcfcfcce0fccff3303b00d30c80f100c3031c3c4cce
noncomputable def c2824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2824t⟩
theorem c2824t_closed : every (GhostNGram.checkLocal c2824M c2824S 1) c2824t.values = true := by
  decide +kernel
noncomputable def c2824 : VerifiedNonhalting4 := ⟨c2824M,
  GhostNGram.check_neverHalts c2824M c2824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2824t_closed)⟩
noncomputable def c2825M : Machine 4 := unpackMachine4 25353445237
noncomputable def c2825t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3303fc00f1cc0c8300e00f300fcc000c0000c00330c031
noncomputable def c2825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2825t⟩
theorem c2825t_closed : every (GhostNGram.checkLocal c2825M c2825S 2) c2825t.values = true := by
  decide +kernel
noncomputable def c2825 : VerifiedNonhalting4 := ⟨c2825M,
  GhostNGram.check_neverHalts c2825M c2825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2825t_closed)⟩
noncomputable def c2826M : Machine 4 := unpackMachine4 25417493217
noncomputable def c2826tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31330c4c331cfcc00f300fcc0c0310ccc33c3000cc33030000c030300f0c33330
noncomputable def c2826tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33334c3cd30334cf0d003340ccd33034cff130034ccf1303c40cf130fc4c30d
noncomputable def c2826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2826tll c2826tlr
noncomputable def c2826trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf038330ecc03b3ff20c0383c0ecf3cb3f32cc3cb3c3233f373032ccccb33f2
noncomputable def c2826trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff303fc3ff3cffccccff0cfcf33cecff3b30ce0fc3b3f0ecf33b33f3
noncomputable def c2826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2826trl c2826trr
noncomputable def c2826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2826tl c2826tr
noncomputable def c2826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2826t⟩
theorem c2826tll_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tll.values = true := by
  decide +kernel
theorem c2826tlr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tlr.values = true := by
  decide +kernel
theorem c2826tl_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2826tll c2826tlr (by decide +kernel) c2826tll_closed c2826tlr_closed
theorem c2826trl_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826trl.values = true := by
  decide +kernel
theorem c2826trr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826trr.values = true := by
  decide +kernel
theorem c2826tr_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2826trl c2826trr (by decide +kernel) c2826trl_closed c2826trr_closed
theorem c2826t_closed : every (GhostNGram.checkLocal c2826M c2826S 2) c2826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2826tl c2826tr (by decide +kernel) c2826tl_closed c2826tr_closed
noncomputable def c2826 : VerifiedNonhalting4 := ⟨c2826M,
  GhostNGram.check_neverHalts c2826M c2826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2826t_closed)⟩
noncomputable def c2827M : Machine 4 := unpackMachine4 25417573217
noncomputable def c2827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400f103fc43ff0000c033f003fc0c031
noncomputable def c2827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303fc3fce0cfcc300e03ff4cffdcc0c833ce
noncomputable def c2827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2827tl c2827tr
noncomputable def c2827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2827t⟩
theorem c2827tl_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tl.values = true := by
  decide +kernel
theorem c2827tr_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827tr.values = true := by
  decide +kernel
theorem c2827t_closed : every (GhostNGram.checkLocal c2827M c2827S 2) c2827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2827tl c2827tr (by decide +kernel) c2827tl_closed c2827tr_closed
noncomputable def c2827 : VerifiedNonhalting4 := ⟨c2827M,
  GhostNGram.check_neverHalts c2827M c2827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2827t_closed)⟩
noncomputable def c2828M : Machine 4 := unpackMachine4 25481573217
noncomputable def c2828tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fd003c40ff1303f43ff0000c033f003fc0c031
noncomputable def c2828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff03f383fce0cfcc300e03ff4cffdcc0c833ce
noncomputable def c2828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2828tl c2828tr
noncomputable def c2828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2828t⟩
theorem c2828tl_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tl.values = true := by
  decide +kernel
theorem c2828tr_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828tr.values = true := by
  decide +kernel
theorem c2828t_closed : every (GhostNGram.checkLocal c2828M c2828S 2) c2828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2828tl c2828tr (by decide +kernel) c2828tl_closed c2828tr_closed
noncomputable def c2828 : VerifiedNonhalting4 := ⟨c2828M,
  GhostNGram.check_neverHalts c2828M c2828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2828t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
