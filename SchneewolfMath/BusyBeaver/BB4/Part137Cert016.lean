import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c827M : Machine 4 := unpackMachine4 85283497
noncomputable def c827tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c0c0f0f03c0ccf0f30c3c330000c3c030030c3cf30
noncomputable def c827tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc10f0f000c13c304303cf0fc0cff0f3fc00c3c
noncomputable def c827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50160) c827tll c827tlr
noncomputable def c827trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330e0f3c8f00e3f03803323cf043fc13ff0430f2
noncomputable def c827trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff030cc0cf3030fc0cf00303c383f0e3fc38fc03
noncomputable def c827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c827trl c827trr
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13249) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c827t⟩
theorem c827tll_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tll.values = true := by
  decide +kernel
theorem c827tlr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tlr.values = true := by
  decide +kernel
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50160) c827tll c827tlr (by decide +kernel) c827tll_closed c827tlr_closed
theorem c827trl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827trl.values = true := by
  decide +kernel
theorem c827trr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827trr.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c827trl c827trr (by decide +kernel) c827trl_closed c827trr_closed
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13249) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 149283497
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ef00fc320cc8cf2c0040c100c0c3cf0f0c32
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 213283497
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fcf2f03bf32ccc8f3233cbc32c0c8c32030403030f3c3cc304332
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 277283497
noncomputable def c830t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03000f003f3cbf3233cbc0ecccb0c10ccbc3c00c0c3c0304f32
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c830t⟩
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  decide +kernel
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 469291497
noncomputable def c831t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00ff030c38cf2f03bf0e30340c1330733000c303030f0332
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  decide +kernel
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 469315497
noncomputable def c832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f00ccf2003bc0e0304c0d00c0c3c3004332
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  decide +kernel
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 469371497
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ef00c33233f7cfd33c80c130f4c3c00c3c30f0f3c3d
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 533283497
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00c00e303bc0e030433200c003c30f0cf2
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 1877283497
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0cc0ffc3bc0e0c3bc030cc80c1330733000c303030f0cf2
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 8277283497
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc0e300fc03030433200c003c30f0cf2
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 10837283497
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f003bc0ef00c33200c0c3c0304cf2
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 15957283497
noncomputable def c838t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ff00c03ff03800e3038c030ccbc010304c3c00c003c3004cf2
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  decide +kernel
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 21077283497
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33cbc0ef00c0c100c0c3c03f0332
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 23637283497
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0cc3ffc380cef00c33233c8c3c00c03300307c0e
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 725291497
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03070c13334c3c00c3c30c0f3c3c
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc0e30cccf2ccc8f32fccbcf2
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 725299497
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00cb0c1c034ccdf0f000100c3c3030f00c1
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccf2f3cbc0eccc8f3230cbc320ccbf32
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 725307497
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c03bc0e33cbccd0cc800e0337c3c0307c3000c0c3030f0ccd
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 725331497
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333cccf2f334332f0380c13cf3f3cf0f0030f0c0c3c0cf0ccd
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 725339497
noncomputable def c845tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bde3b2a4f4ed78eca93d6bde3b2a4f4003aa5293500003b2a4740004a5291d000f294a4d400059522017bde00222f00000003201000e00222d000000001803c6a0000601f1a80001806bde00222f00004a52201
noncomputable def c845tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x788003b556bde01d9515ef780765457bdf294a4f4ed7ca5293d6bdf294a4f400380765457bdea94a4f4ed7aa5293d6bdea94a4f5ef7d95293d3b5f654a4f5af7d95293d01daa94a4f4076ca5293d
noncomputable def c845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31903263037) c845tll c845tlr
noncomputable def c845trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bde3b29f28ed78eca7ca6bde3b29f29ef780767aa3b5e01d9ea9af780767aa01da3b29f28003aa52692000e000da48003d95269201da000103800000643820000a910e080004a443827bde0001038003ca52692
noncomputable def c845trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef88000aa37bde000df680788000aa37bdf2949f28ed7ca527ca6bdf2949f29af780037da7bdea949f28ed7aa527ca6bdea949f29ef7d9527ca3b5f6549f29af7d9527ca01daa949f28076ca527ca
noncomputable def c845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31903262666) c845trl c845trr
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128290528085) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1da5292a52b2a43b280018000), (unpackWindows 8 3 5 0x7be203c5ef7b5ef3b5e03b40038000), c845t⟩
theorem c845tll_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tll.values = true := by
  decide +kernel
theorem c845tlr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tlr.values = true := by
  decide +kernel
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31903263037) c845tll c845tlr (by decide +kernel) c845tll_closed c845tlr_closed
theorem c845trl_closed : every (GhostNGram.checkLocal c845M c845S 2) c845trl.values = true := by
  decide +kernel
theorem c845trr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845trr.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 2) c845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31903262666) c845trl c845trr (by decide +kernel) c845trl_closed c845trr_closed
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 2) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128290528085) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 725347497
noncomputable def c846tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c0f0f0fc3c0fcf0ff0c3f330000c3f030030c3ff30
noncomputable def c846tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfccd0f0f000c13c334303cfcfc0fff0fffc00c3c
noncomputable def c846tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c846tll c846tlr
noncomputable def c846trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330e0f3c8f00e3f03803323cf343fcd3ff3430f2
noncomputable def c846trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff330ccccf3330fcccf03303c383f0e3fc38fc33
noncomputable def c846tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c846trl c846trr
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c846t⟩
theorem c846tll_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tll.values = true := by
  decide +kernel
theorem c846tlr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tlr.values = true := by
  decide +kernel
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c846tll c846tlr (by decide +kernel) c846tll_closed c846tlr_closed
theorem c846trl_closed : every (GhostNGram.checkLocal c846M c846S 2) c846trl.values = true := by
  decide +kernel
theorem c846trr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846trr.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 2) c846tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c846trl c846trr (by decide +kernel) c846trl_closed c846trr_closed
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 2) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 725371497
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ef0cfcfd0cc8cf2f0f00c100c3c3030f0cfd
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 725379497
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc0e30cccf2f3f4332303bc3df0040c130f0030f0c003cf0f0cfd
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 725387497
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ef0cfcfd0cc8cf2f0f00c100c3c3030f0cfd
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 789283497
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3333c8c0ef03bc010304c3c00c003cf0f0332
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 917283497
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccf2f0380c100c0c3cf0f0332
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 2325283497
noncomputable def c852tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fc3c3f0f03c0ccf0f33c3c330f3cc00c30000c3c030f30c0c0f0
noncomputable def c852tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc10cf043cfc00304f0c10f0f030fcf3fc0303c030f00cfc
noncomputable def c852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c852tll c852tlr
noncomputable def c852trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc38ff0e0cc38f30e03c383cf23c03803320ff04ffc10c3c8fc0e
noncomputable def c852trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f3fc3cfc0f0cc3cf30f0fcccff333f0cc33333ccccf00f
noncomputable def c852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c852trl c852trr
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c852t⟩
theorem c852tll_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tll.values = true := by
  decide +kernel
theorem c852tlr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tlr.values = true := by
  decide +kernel
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c852tll c852tlr (by decide +kernel) c852tll_closed c852tlr_closed
theorem c852trl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852trl.values = true := by
  decide +kernel
theorem c852trr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852trr.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c852trl c852trr (by decide +kernel) c852trl_closed c852trr_closed
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 3605283497
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f33cbc320ccbc0e0307cfcc007c3c00c0c3c33f0c32
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 4885283497
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3203070c1c0c8cfc00c0c3cf0f3cfc
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3cbc0ef0cff320ccb3323cc8cf2
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 1) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 11285283497
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0ff03800e3038c330cc8cfc0304c3c00c003c03f0cf2
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 12565283497
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0efc38cf20f043323fc8cfc3ff0c3c00c00f03cf00c1
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3fcf3ffcfc33ff38033fccc00f
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 16405283497
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf004cfcf3f3c3c00c003c30f00fc
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330ffc0e0cc8cf23038c33
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 24085283497
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccef03bf0e33c80c10cc8ff20ff0f3c33f0c3c00c03300cf0ffc
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcffff3f0fccfff3cff3333cffce0f38fcef0ccff3
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 25365283497
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbc0e0f0433233c8cfc3ff0c3c00c03f03cf00c1
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fcfff3ff3bc33f3cfc3f
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 1109291497
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33370c103370cd30f3c3c00c003cc0f00c1
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3cbc0e30cff320ccb3323cc8cf2
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 1109371497
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc0e0304cfd00c0c3cf0f3cfd
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 1173283497
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0efc3833233c8ff20cf0f3c00c033030f00c1
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3ff3bc33f3383ce3f3bf33
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 2517283497
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0c10ccb33230f3c3c00c003cc0f00c1
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc3333cbcf2f03bc33
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 8917283497
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0efc3833233c8ff20cf0f3c00c033030f00c1
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3fff3333c3cf33cfcf3ff3bc33fcccff3
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 11477283497
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33333c30efc3bc330cc8cf200c0c3c0307c0e
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 15317283497
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc0ef0cccff030433200c0c3cf0f0cf2
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 21717283497
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff33cbc0ef0cc0c100c0c3c0ff0332
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 24277283497
noncomputable def c868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0cc8cf23fc8f3c00c033030f00c1
noncomputable def c868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff3cfff333ffc33f3383ceff3bf33
noncomputable def c868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c868tl c868tr
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868tl_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tl.values = true := by
  decide +kernel
theorem c868tr_closed : every (GhostNGram.checkLocal c868M c868S 1) c868tr.values = true := by
  decide +kernel
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c868tl c868tr (by decide +kernel) c868tl_closed c868tr_closed
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 21283537
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33bfcef038cf23fcbf0e0f040fc0304c3c00c03f03cf0332
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 2581315557
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd00c80cdc334ccd00040c100c0c3cf0f30c1
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03ccf2f3cbc0eccc8f3230cbc320ccbf32
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 15381315557
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf2003bc0e03040cd00c0c3c3004332
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 85355557
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcceff3bc0e33c8ff2fc380cd03043c130f003003c03f03cf0332
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 149355557
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccf2f0380cd00c0c3c0304332
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 213355557
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e0c0c0f233c8c0e03040cd00c003c30f0332
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 405355557
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333cbc0efc380cd00c0c3c0304332
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 597355557
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc0efc38003033433200c0c3c0304cf2
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 725355557
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccfcceff3bc0e33c8ff2fc383cd03040cd30f003033c0ff03cf0332
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 789355557
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0e0ccccf2f03830e33040cd00c0c3c0304332
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 853355557
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccf2f0380cd00c0c3c0304332
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 1045355557
noncomputable def c880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f33bfcef038cf23fcbf0e03340c10f04c3c00c00f03cf0332
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c880t⟩
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  decide +kernel
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 1109355557
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333cbc0efc380cd00c0c3c0304332
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 1173355557
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0e0ccfc0e33c8c0e3c380cd0cc8c3c00c003c03040f2
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 1237355557
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30ccc0f3f33bc0efc3bfce33c80cd0cc8f3c00c0c3c0304ff2
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 2581395557
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff038c0f0cc8c32f0c8cf233f40c103f7c3c00c0c3cc007cfd
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 15381395557
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e30fc33233c8c0ef0040c100c003c30f00fd
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 85435557
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fcceff3bc0e33c8ff2fc380fd03043c103f003030f0f3c0ff0332
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 149435557
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccf2f0380fd00c0c3c0304332
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 213435557
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0f0ccf2f03bf0e03040fd00c033030f0332
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 405435557
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383c3fc38ff2f03bcce0cc80c103f4c3c00c03303cf0cf2
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 533435557
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0f0ff0e3fcbc0ef3380fd0cc8f3c00c0c3c0304cf2
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 597435557
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3000c303f33bc0efc3bfce33c80fd0cc8f3c00c0c3c0304ff2
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 725435557
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcceff3bc0e33c8ff2fc383fd03040fd33f003030f0f3c3ff0332
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 853435557
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0fcccf2f03bf0e03040fd00c0c3c0cf0332
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 1045435557
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f33bfcef038cf23fcbf0e03f40c10f04c3c00c03f03cf0332
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 1109435557
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f3fc38ff2f03bcce0cc83c103f4f3c00c0c3c0304cf2
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 1173435557
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80fd0cc8f3c00c0c3c0cf00c1
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfceff38cce3fcbc0efc3bcce
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 1237435557
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0fcff0e3fcbc0ef3380fd0cc8f3c00c0c3c0304cf2
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 21283577
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce33cbc0efc380c100c033030f0332
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 1493283597
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00ef0380c3030433200c003c30f0cf2
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 1557283597
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0e030c00f030433200c003c30f0cf2
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 1685283597
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0cf33cbc0efc3833c030403c00c033030f0332
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 1813283597
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33cbc0e030c0c100c003c30f0332
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 1877283597
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033c003f03bf0e0c0c0c10cc8c3c00c003c0cf0cf2
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 2197283597
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3304fc10cf0f3c03073f000f333000c3030c3c0c3c
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0f033ffce03ccc0f0c3bf0e33c8ff2f03bcce
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 2325283597
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04f3c0304c3c00c03f000f033c
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ffce03cff0e33c8ff2f03bcce
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 2389283597
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffce03cff0e3fcbc0ef33833203043c10cf003000f0c3c3cf0cf2
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 2453283597
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033ff0e0fcbc0e33380c10cc8c3c00c003c0cf0cf2
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 2581291597
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf2f03800d00c0c3c0304332
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 2581299597
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c800dc03403200040c100c0c3cf0f30c1
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0e033f0cffcc8cf20ccb3323ccbcf2
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 2581307597
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb00d00c8c3203070c100c0c3cf0f000d
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf33cbcf2ccc8f32fccbc0e
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 2581331597
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf2f03800d00c0c3c0304332
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 2581339597
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e0033c03323c0cbf0320c3c8000d000c80001000c0303c003043032
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 2) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 2581347597
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf33cbc320ccbc0e00c800dc037c3c00c0c3c0304c32
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 2581371597
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c33233cbc0e030403d00c0c3030f00fd
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 2581379597
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccf2003bc0e030403d00c0c3c3004332
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 2581387597
noncomputable def c916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb03d30cbc3203070c100c0c3cf0f003d
noncomputable def c916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333fcf23ccbf3233cbc0e
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c916t⟩
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  decide +kernel
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 2581411597
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fcceff3bc0e33c8ff2fc3833d0f0403d3cf003003c0c3c0304332
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 2581419597
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf2f03803d00c0c3c0304332
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 3861283597
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c00ef03833200c0c3c0304cf2
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 5205283597
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff038003003c33200c0c3c0304cf2
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 5269283597
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332c0c8c32f0c80c1c307c3c00c0c3c0004032
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cff038003fcc8cf2f3c800f
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 5333283597
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c833203070c100c0c3cf0f0032
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf000c00f33cbcf2f03b00f
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 5525283597
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff038003003c33200c0c3c0304cf2
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 5589283597
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c833200cb03230cb0010307c3c00c0c3c00070c1
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc03c0cfc33fc0e000ccf23ccbf32f3c800f
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 5653283597
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb03230cbc3203070c100c0c3cf0f0032
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f033f0cff038003fcc8cf2f3c800f
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 5909283597
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c00ef038033030433200c0c3c3004cf2
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 6165283597
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc83c10cc8cf230f0f3c00c00f00fc00c1
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3f3003c30f00cc333fc3bcceff380f3
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 6229283597
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff038033003c33200c0c3c0304cf2
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 6293283597
noncomputable def c929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380f233c83f20cf00c100c003c30f0332
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cc00f0c3c0333c3bf0e3338333
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c929t⟩
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 7701283597
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33cbc0efc380c100c033030f0332
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 8981291597
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc803320ccc8030d0030403c1030c8333c0f0f0fc3c0c0f00030003c00cf03c0f00301
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf0033c30cf3c338f30efcc38fcce3f038f00efc038fcf23c3c83cf20cfcbfc0e
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 2) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 8981299597
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230c830d3c37f0d0c040c100c0c3cf0f30c1
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff0e033cccf33cbcf20cc8f32fccbc0e
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 8981331597
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33200304030d030c8f03c000c00c300c0f00301
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33ffc0e0033ff00e0c3c8f0f23c038fc0e
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 2) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 2) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 8981339597
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d3037c0d0c343010307c3c00c0c3c000400d
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03bf0e033ff3233c833230cbc323ccbcf2
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 8981347597
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cffc03800cf3c3c833320c3c8f00e030c800c100c34f03c000c0303c00c040332
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 2) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 8981371597
noncomputable def c936tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3c3fc3ff000c0cf0f3c0c3c
noncomputable def c936tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3cf7f3d0ff40c13ff3ffc0c0433d
noncomputable def c936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c936tll c936tlr
noncomputable def c936trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc8cf2f3c8ff20cc8f3200c8c32f0cbf32
noncomputable def c936trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffc3bcceff38ccf
noncomputable def c936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c936trl c936trr
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c936t⟩
theorem c936tll_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tll.values = true := by
  decide +kernel
theorem c936tlr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tlr.values = true := by
  decide +kernel
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c936tll c936tlr (by decide +kernel) c936tll_closed c936tlr_closed
theorem c936trl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936trl.values = true := by
  decide +kernel
theorem c936trr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936trr.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c936trl c936trr (by decide +kernel) c936trl_closed c936trr_closed
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 8981379597
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc830c100cf40c323c0f00301000c00c300c0f000c1
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cfff038030e0033ff00e0c3c8f0f23c038fc0e
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 2) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 2) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 8981387597
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8f3dfcf40320c040c100c0c3cf0f033d
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ff0e033cccf33cbcf20cc8f32fccbc0e
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 8981411597
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3200cc8333200cf400c100f040c320ccf03c3c3f0f0303c000c00cf03c0f00301
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf0033c30cf3c338f30efcc38fcce3f038f00efc038fcf23c3c83cf20cfcbfc0e
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 8981419597
noncomputable def c940tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf043010304f3c00c0c3cf0f3f3c
noncomputable def c940tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff43fd3ff4cfd3cf7f3d03f7cfd
noncomputable def c940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c940tll c940tlr
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333fccef03bf0eff38ff233cbcf23cc8c32f0c8332fccbff2
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c940t⟩
theorem c940tll_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tll.values = true := by
  decide +kernel
theorem c940tlr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tlr.values = true := by
  decide +kernel
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c940tll c940tlr (by decide +kernel) c940tll_closed c940tlr_closed
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 10261283597
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf33cbc0e030403030f0332
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 11605283597
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffce0c0ff0e3fcbc0ef33833203043c130f003003c03f03cf0cf2
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 11669283597
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0e0c0c33200c0c3c0304cf2
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 11733283597
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3033fc0e0038c0e0c0c33203c8c3c00c003c0304cf2
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 11925283597
noncomputable def c945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03bf0e0c0c33200c0c3c0304cf2
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  decide +kernel
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 11989283597
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c8f32f0c8332fcc80c100cbc3c00c0c3c0004c32
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3c3ff0f033cc0ff03c303fc38003003c30f
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 12053283597
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf20cc8f32fcc803230cbc3c00c0c3c0307c32
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3c3ff0f033cc0ff03c303fc38003003c30f
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 12309283597
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333033fc0e0c3bf0e330433200c0c3c0304cf2
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 12565283597
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfff38333fc38ff2f03bcce0cc80c10f04c3c00c00f03cf0cf2
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 12629283597
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff03bf0e0ccc33200c0c3c0304cf2
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 12693283597
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c833203c833c00c003c30f00c1
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c33303cff0e303bc0e3c38cce
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 14101283597
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff33cbc0e030403030f0332
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 15381291597
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04f3c0304cc1c3c33f000c3030ccc0c3c
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fff0ef33bfce3fcbc0e3c3433233c830e
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 15381299597
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff33cbc320ccbc0ef0340c13037c3c00c0c3cc004c32
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 15381307597
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc0dc0c8c3203070c100c0c3cf0f0c0d
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccff33cbcf2ccc8f32fccbc0e
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 15381339597
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d303400100c0c3cf0f00c1
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fccf230cbc320ccbc0e
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 15381347597
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33c800ef038c0d00c0c3c0304332
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 15381355597
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fccf2003bc0e0304c0d00c0c3c3004332
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 15381371597
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff33cbcfd0ccbc0ef0f40c130f4c3c00c3c30f0f0cfd
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 15381387597
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc0e0cc8cf203fcc3df0f7c3c00c0c3c0307c32
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 15381419597
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcceff3bc0e33c8ff2fc380fd30f4f3d030403030f0f3c0f04332
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 15381427597
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3380ff33cbc0efc38c3d3cf4c3c00c03300304332
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 15381435597
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf2f038c3d00c0c3c0304332
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 16853283597
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc303fc00e303bc0e030433200c003c30f0cf2
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 17045283597
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc303fcf0e303bc0efc380c10cc803c00c033030f0cf2
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 17109283597
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3323cc803230cbc32f0f030100c003c30f00c1
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0c303fccfff038f0e33cbcf2303bf0e
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 17173283597
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0ef0380c3030433200c003c30f0cf2
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 17685283597
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203043c10cc8c3c00c03f000f0f3c
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffce03cff0e303bc0e3c3bcce
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 17749283597
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83c10cc8f3c00c003c30f00c1
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffce03cff0e303bc0e3c3bcce
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 17813283597
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33380f33c38c0ef03bf0e33c80c10cc8c3c00c003c0cf03f2
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 18005283597
noncomputable def c971tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf303c30f3c3cc3c33f000c3030ccc003c
noncomputable def c971tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcc13f07fc1cff00c13cf3f3cc3f0cc1
noncomputable def c971tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c971tll c971tlr
noncomputable def c971trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffcef00ff033c3bf0e3fcbc0e0c3bcce
noncomputable def c971trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3f03fccff30ffc3ff30cfc3ff0cf3f
noncomputable def c971tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c971trl c971trr
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c971t⟩
theorem c971tll_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tll.values = true := by
  decide +kernel
theorem c971tlr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tlr.values = true := by
  decide +kernel
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c971tll c971tlr (by decide +kernel) c971tll_closed c971tlr_closed
theorem c971trl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971trl.values = true := by
  decide +kernel
theorem c971trr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971trr.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c971trl c971trr (by decide +kernel) c971trl_closed c971trr_closed
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 18069283597
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ff03bc03f0fc33230cbc32c00403030f3c3c0304cf2
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 18133283597
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323cc8c32f0c833203070c100c0c3cf0f3032
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccfff00cc3f33cbcf2f03bc3f
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 18325283597
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03bc0330fc33200c0c3c0304cf2
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 18453283597
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0fff03bc03030c33233c8c3c00c003c0304c0e
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 18709283597
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf00e3c0cc303f003040332000c0303cfc00430f2
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 18965283597
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e030433233c8cfc00c0c3cf0f3cfc
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 19093283597
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0efc38cf20fc8ff23cf00c100c0c3c0cf0332
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03ffcf3ffccc3ff0cff33f338fceff380f3
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 20501283597
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff380fffc38ff2f03bcce0cc80c10f04c3c00c03f03cf0cf2
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 21781283597
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce03fff0e3fcbc0ef3383c10cc8f3c00c0c3c0304cf2
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 23125283597
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc303fff0e0fcbc0e33380c10cc8c3c00c003c0cf0cf2
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 23253283597
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0fffc3bc0e0c38cce0fc833233c833c00c0c3c030400e
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 23317283597
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc80f233c833c00c003c30f00c1
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfcccef038f0efc380c3
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 23445283597
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc303fff0e0fcbc0e33380c10cc8c3c00c03300cf0cf2
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 23509283597
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f320cc8f3230c80c100cbc32fcf033c3cf0c3c00c0330f0f0301
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccffff383ce3f380c3333bc0efc38ff2f3c83f2ffcbcce
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 23573283597
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c0fff03bf0e333833233c833c00c0c3c03043f2
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 23637283597
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0ff000ff0e33383030fc833233c833c00c0c3c0307c0e
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 23765283597
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303fff0e0fcbc0e33380c10cc833c00c0c3c3cf0cf2
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 23893283597
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33380f33c38c0ef03bf0e33c80c10cc8c3c00c003c0cf03f2
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 23957283597
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcccefc380ce03cc3f20cc8cf20cf00300cc0c3c0307c0e
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 24085283597
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203043c10cc833c00c03f030f0f3c
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3f3bfce03cccce3fcbc0efc3bcce
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 24149283597
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20f0433233c8f3c00c0c3c0cf00c1
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffce03cfccef03bf0e3338fce
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 24213283597
noncomputable def c993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0fff03bf0e333833233c833c00c0c3c03043f2
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c993t⟩
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  decide +kernel
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 24277283597
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc8cf20fc8f3c00c0c3c0cf00c1
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f30fccfcefc38ccef33bfce
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 24533283597
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c303ffc0efc380ce030433200c033030f0cf2
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 24725283597
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0fff33bc0efc3bfce33c80c10cc8c3c00c03303cf0ff2
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 24789283597
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc8cf20cc8c32f0c8f320307f3c0c07c3c00c0c3c3cf0032
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffcceff3bc0e3fcbff2fc383c3
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 24853283597
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c303ffccef03bf0eff3833233c8f3c00c0c3c0304ff2
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 25365283597
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffff383f3fc38ff2f03bcce0cc80c10f04c3c00c03f03cf0cf2
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 25429283597
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0fff33bc0efc3bfce33c83c10cc8f3c00c0c3c0304ff2
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 25493283597
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff20cc8cf20fc8f3c00c0c3c0cf00c1
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f30fccfcefc38ccef33bfce
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 88515217
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00ccf23ccbf32f3cbc0d0ccb0c100c00c13037332
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 152515217
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f034032c0cb0c100c00010304c0d
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2f03bf320ccb3323cc8cf2
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 280515217
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf003f3cbf3233cbc0ecccbc0d0ccb0c100c00c13034f32
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 1688515217
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf2f03b00330340cd00c0c300304332
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 11928515217
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003003ccf2f03800330340cd00c0c300304332
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 14488515217
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccf2f03b00330340cd00c0c300304332
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 24728515217
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c03fc00fc0efc3b3030cc8c0d033433000c0c300304cf2
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 8280515217
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03b003300c33200c00c13034cf2
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 14680515217
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fccf2f03b00330340cd00c0c300304332
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 21080515217
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03833233c8ff20f04c0d00c00f00304f0d
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0f0c3cf0cc03f33bfcec00f303
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 2008515217
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337c0d03370c100c0c300304c0d
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0ec0cccf2ccc8f32fccbcf2
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 3288515217
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cbc0d03370cd03070c100c0c300004c0d
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf2f03b0333ccbf32f0c8332ccc8cf2
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 4568515217
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80cdc334032c304c0d00c0c300307c0d
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cbc0ec0cff320ccb3323cc8cf2
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 5848515217
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f0340cdc3370c100c0c300304c0d
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cfcf23ccbf3233cbc0e
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 8408515217
noncomputable def c1016tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0040c1000700130073303cc0c3000c30300cc0cf0
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd00c80cdc3343cdc034c0d3307cc10037c0d
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1016tll c1016tlr
noncomputable def c1016trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e3038cf2f3c800eccc8f3230cbc320ccbf32
noncomputable def c1016trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f033c333cccc00ffc380330c3b30e3c3b033
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1016t⟩
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tll.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tlr.values = true := by
  decide +kernel
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016trl.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016trr.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 9688515217
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd00c8c0df0340cdc0040c100c0c3000070c1
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033003ccf2f3cbc0eccc8f3230cbc320ccbf32
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 10968515217
noncomputable def c1018tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80cdc334032c304c0d00c0c300307c0d
noncomputable def c1018tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf2f03b0333ccbf32f0c8332ccc8cf2
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1018t⟩
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tl.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018tr.values = true := by
  decide +kernel
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 12248515217
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332f0340cdc3370c100c0c300304c0d
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033c0cfcf23ccbf3233cbc0e
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 14808515217
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337c0d03370c100c0c300304c0d
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ec0cccf2ccc8f32fccbcf2
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 16088515217
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3203370cd303400dc037c0d0304c01f00400100c0c30c0070c1
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f00cf033303800ec03bc0e33c8f32fcc833230cbc32cccbcf2
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 17368515217
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0340cdc3370c100c0c300304c0d
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3cbc0ec0cff320ccb3323cc8cf2
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 18648515217
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337c0d03370cd03070c100c0c30f0c0c0d
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff03330cc03f33cbcf2ccc8f32fccbc0e
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 22488515217
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337c0d03370c100c0c300304c0d
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc0ec0cccf2ccc8f32fccbcf2
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 23768515217
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0cc8c0df0340cdc30400d00c0c30030700d
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303300fcc0ef038033c3c8cf23ccbf3203cbcf2
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 792515217
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0c8c0d003700df037c01030700100c000130070c1
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0ccc0e003b00ef03bf3233cb332f0c83323ccbcf2
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 920515217
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0ccc33f3cbf3233cbc0ecccbc0d0ccb0c100c00c13034f32
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 12568515217
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33233c8c0d3c343cd3fc00c100c00f033c03c1
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3f333c3cf3f3ff3b033f03bf0ef338333
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 25368515217
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc8c0d3c343cd3fc00c100c0cf00fc03c1
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f3cfcc0ffff3b0333fcbc0ef33b0f3
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 8920515217
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e0cc8cf23fc8c0d00c03300304f0d
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33cf3f33fcf333f33bfcec0cf0f3
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 21720515217
noncomputable def c1031tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff23c3433233c83c100c03f00304c0d
noncomputable def c1031tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3f33fcf0f3f33bfcec0cccf3
noncomputable def c1031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1031tl c1031tr
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031tl_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tl.values = true := by
  decide +kernel
theorem c1031tr_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031tr.values = true := by
  decide +kernel
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1031tl c1031tr (by decide +kernel) c1031tl_closed c1031tr_closed
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 88531297
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f038c0d00c000c0304332
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 280531297
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f038c0d00c000c0304332
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 600531297
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f038c0d00c000c0304332
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 728531297
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3400c0304c0d3cc0cf000c0c300cc0ff0
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcceff380333fcbc0e0f3433233cbf0e
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 920531297
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccb0c13037c0d3033c0c00c000cc0300c1
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3300cf03330cfcf23ccbf3233cbc0e
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 1240531297
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303cffcefc3bcce00ccff20cc8cf2303403000300c13c37c0e
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 88531397
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf2f038c0d00c000c0304332
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
