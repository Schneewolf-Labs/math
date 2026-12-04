import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part032
noncomputable def c499M : Machine 4 := unpackMachine4 8386379287
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcfc00f000c80f320c0cc03c10c0f4f0cc00000f0000000400fd
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 10946379287
noncomputable def c500tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22b320100013acc806ebbd67574c01db59d5d31abbd67574c00000008804076811574c6aee0455d31abb8000420000000004000768000408baee0001082ebb811574c
noncomputable def c500tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b560022b757758008add000e0022ad4003a2b3ab5000f3acead4076d6759ad6aef59d66b5abb81159ad000159d667407681159adbaee04566b6ebbd6759ad
noncomputable def c500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1137053) c500tll c500tlr
noncomputable def c500trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38002693000e8acda4dabbd6705babaee04416e8076d6705babaef59c16e8000566438201da04416e9775ceb3add5dd68aceb74ed5ceb3add00000110e09abb81105ba
noncomputable def c500trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b5d3ace15d7774eb38575ddc002215ced722b38575ddc8ace15ced5ceb3bc35dd73acef0ced5a2b3bc33b560022f0d7758008bc35dd68acef0ced70008857
noncomputable def c500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022047891) c500trl c500trr
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019420031709) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x159d408aceb3456600200010000), (unpackWindows 7 3 5 0x175ddabb80ed5dd676ac0038000), c500t⟩
theorem c500tll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tll.values = true := by
  decide +kernel
theorem c500tlr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlr.values = true := by
  decide +kernel
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1137053) c500tll c500tlr (by decide +kernel) c500tll_closed c500tlr_closed
theorem c500trl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trl.values = true := by
  decide +kernel
theorem c500trr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trr.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022047891) c500trl c500trr (by decide +kernel) c500trl_closed c500trr_closed
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019420031709) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 12226379287
noncomputable def c501tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff303f3c03fc03ff00fc303fc003cc03f00000000f0003f003f300
noncomputable def c501tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3d3f0f40fc10c0f4f03d3ff3000013c330fccc3cf3003c1
noncomputable def c501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262080) c501tll c501tlr
noncomputable def c501trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c333f0cc0f320c0ccf0330f3f403fd3fcf400fd0c3f40032
noncomputable def c501trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3cff3f3fcf0ff033fcccff003fcc0f3fccc33f30ffcfc30f
noncomputable def c501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c501trl c501trr
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c501t⟩
theorem c501tll_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tll.values = true := by
  decide +kernel
theorem c501tlr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tlr.values = true := by
  decide +kernel
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262080) c501tll c501tlr (by decide +kernel) c501tll_closed c501tlr_closed
theorem c501trl_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trl.values = true := by
  decide +kernel
theorem c501trr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501trr.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 2) c501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c501trl c501trr (by decide +kernel) c501trl_closed c501trr_closed
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 2) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 21186379287
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d3f330000100f04fcc000000f0003c300f0cc
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cfc33f3f00fc0f32003f40cfd000c83033
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0xf0c0), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 706379327
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf303fc00003c00fc0000c
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33230ccf333cf40fd00043c130f4032
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 706379347
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7f0cf333fccf303fc00003c00fc03c0c
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330ccf3333cc03230f4f3d03f4332
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 3266379387
noncomputable def c505tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304001c007ccc0003c00f033fcc
noncomputable def c505tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff40fdcf04c3df0f4cfd
noncomputable def c505tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c505tll c505tlr
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fc0f3c3fff3f3ccff3303fc33fcc8c330cc803230cbc323cc8cf3
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c505t⟩
theorem c505tll_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tll.values = true := by
  decide +kernel
theorem c505tlr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tlr.values = true := by
  decide +kernel
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c505tll c505tlr (by decide +kernel) c505tll_closed c505tlr_closed
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 8386379387
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x40c1f333c0cfc33fccff03f00f303c000000c003c0000c
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ccf330ccf333fcc0320cc8f3d00f4c3d03f4033
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 9666379387
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c1f333fcc0007fc0f033f000003c00f303f0c
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3cf3333ccff300c833230f4f3d03f4c33
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 12226379387
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c1ff33f0cf330001ff03f00f303c000000c003c03c0c
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3cff33ccccf3003c33200cc0fd30f4f3d00c8c33
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 14786379387
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10f07f0cf333fccf303fc00003c00fc03c0c
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccf33fccc3f0cc8c333cf40fd00c8f33
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 18626379387
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff40fd30f7c3d33f7fcc0007c0c0003c00f3303c1
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3f3fcfff3f0ffc3333cc332fff403230cfcf3
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 21186379387
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x40c1f333f0c0333fccff03cc03f03f000003c003303c0c
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccf30cccf333fcc0320cc8f3d30f433d03f4c33
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 22466379387
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10f07f0cf333fccf303fc00003c00fc03c0c
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccf33fccc3f0cc8c333cf40fd00c8f33
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 25026379387
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c1ff30001f333f0c3330fccf033fc03033f000003c00f300f0c
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0cfcf3f00fc3f33fccc3f03ccc333ccc0323cf40fd0cc8cf3
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 706379427
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f43c130f7c3df3f3ffc0003c00f0f0001
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30cc8c3333cfffdf3f43fd3ff4032
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 706379447
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f4f0fd03f04303dfc0f4fffc00004f0fc00000f0003cff003c1
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc3ff3000c80f320c0cc3ffd3fff7f3fd0cff4f3fd03ff7fffd
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 709579467
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0430013c007f0013c000f0fc00000c000f00000001
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33c03bf00e0c0cc000e003f4003203cc8300e
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 712779467
noncomputable def c517tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f30700103070c1f3f3ffc0003c00f0f0001
noncomputable def c517tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdc0f4c3dcf04fc1ff07c3d
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c517tll c517tlr
noncomputable def c517trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0383323ccbf3200c8c32cff4ffdfff7c32
noncomputable def c517trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff3ff38c333c3bf0ef33bc33
noncomputable def c517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c517trl c517trr
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c517t⟩
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tll.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tlr.values = true := by
  decide +kernel
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517trl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517trl.values = true := by
  decide +kernel
theorem c517trr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517trr.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c517trl c517trr (by decide +kernel) c517trl_closed c517trr_closed
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 728779467
noncomputable def c518tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffc3c3f0fcfc3cff0f30000000f0003f000ff00
noncomputable def c518tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf4fc3d3ccf4f03d00f040fc10c0f43c3d
noncomputable def c518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c518tll c518tlr
noncomputable def c518trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3bf00eff03800320c3f43cfd00ff40f32
noncomputable def c518trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc3c330cfcfffcefc33bfccefcf383033
noncomputable def c518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261902) c518trl c518trr
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c518t⟩
theorem c518tll_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tll.values = true := by
  decide +kernel
theorem c518tlr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tlr.values = true := by
  decide +kernel
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c518tll c518tlr (by decide +kernel) c518tll_closed c518tlr_closed
theorem c518trl_closed : every (GhostNGram.checkLocal c518M c518S 2) c518trl.values = true := by
  decide +kernel
theorem c518trr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518trr.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 2) c518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261902) c518trl c518trr (by decide +kernel) c518trl_closed c518trr_closed
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 2) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 731979467
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f3fc03830330c0380f3200038f00e003f403c10c0f4f0fc00000f000000040032
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 741579467
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7ffc0007c3c0003c00f3f03c1
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fff8c33f0cc332f0f80323ff7ffdf0cbcfe
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 744779467
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7c3d0f04c3d03f7ffc0007c3c0003c00f3f3c01
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc33f3fbffef0cc33230f80323ff7ffdf0cbc3e
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 747979467
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7ffc0007c3c0003c00f3f03c1
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fff8c33f0cc332f0f80323ff7ffdf0cbcfe
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 757579467
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f4c3d00043c1f0f7cfc3ff3c3c0003c0033f3ffc
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc33f3fbffef0cfc320ccbffd0ff4ffd00cbc3e
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 760779467
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7ffc0007c3c0003c00f3f03c1
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff3fff8c33f0cc332f0f80323ff7ffdf0cbcfe
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 8386379487
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd30f40010f07c3df3f0f3cfcf0c3c0003c00f0f3ffc
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcfffcfcf33fcfc0ff0cc33230cfffd0ff4ffd00c8cf3
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 9666379487
noncomputable def c526tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f3c3cfcf3cc00003c00fc03fc0
noncomputable def c526tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7f3d03f7c3d00043c130f4f3d
noncomputable def c526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c526tll c526tlr
noncomputable def c526trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0cc0320ff4ffdfff4332
noncomputable def c526trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff333cfcf33fcfc0f
noncomputable def c526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c526trl c526trr
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c526t⟩
theorem c526tll_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tll.values = true := by
  decide +kernel
theorem c526tlr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tlr.values = true := by
  decide +kernel
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c526tll c526tlr (by decide +kernel) c526tll_closed c526tlr_closed
theorem c526trl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526trl.values = true := by
  decide +kernel
theorem c526trr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526trr.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c526trl c526trr (by decide +kernel) c526trl_closed c526trr_closed
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 12226379487
noncomputable def c527tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3fc0f0f3f3c3c03f000000c00f003cc0
noncomputable def c527tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4f3dfcf40fd00f4c3d00040c10f07c3d
noncomputable def c527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c527tll c527tlr
noncomputable def c527trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccc33f0ccf3300c83320ff4ffdfff4033
noncomputable def c527trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf003cc0ff3ccff3ffcfc0f
noncomputable def c527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c527trl c527trr
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c527t⟩
theorem c527tll_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tll.values = true := by
  decide +kernel
theorem c527tlr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tlr.values = true := by
  decide +kernel
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c527tll c527tlr (by decide +kernel) c527tll_closed c527tlr_closed
theorem c527trl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527trl.values = true := by
  decide +kernel
theorem c527trr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527trr.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c527trl c527trr (by decide +kernel) c527trl_closed c527trr_closed
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 14786379487
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7ffc0007c3c0003c00f3f03c1
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffccf33fcfc3f0cc8c333ff7ffd00cbc33
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 18626379487
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7ffc0007c3c0003c00f3f03c1
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffccf33fcfc3f0cc8c333ff7ffd00cbc33
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 21186379487
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f4c3d00043c1f0f7cfc3ff3c3c0003c0033f3ffc
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff33ccff3f0fc33230cfffd0ff4ffd00cbc33
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 22466379487
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7ffc0007c3c0003c00f3f03c1
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffccf33fcfc3f0cc8c333ff7ffd00cbc33
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 25026379487
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfdf0f43c130f40fdfff3cfc3ff3c3c0003c0033f0001
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff0fcfc3333cc332fff403230ccff3
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 706379527
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c0ff03f000003c00f303c3c
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cc8c333cccf3d03f43c1000430130f4032
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 706379547
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40010f07cfc0003c00f0f3ffc
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccc3333cc03233f43fd3ff4332
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 715979567
noncomputable def c535tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x576e77db8815d9dc000000088040002bb720101e20176773db8805d9dc000000004028d4800010001e20001420078815d9dc
noncomputable def c535tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf6fddbe36ebcea000068af3a80001aa807f76f8dbadf9c2edf1440000044382f3a80176ed4003800aec53f9c2edf14400076e4382
noncomputable def c535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2011789536933) c535tll c535tlr
noncomputable def c535trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3f9c000a9dbdbf005d74e01fc0575d3bdbf015d74e3fb6aecfd1b7edabb3f463fb62ecfd1b7ed8bb3f46000eaecfd1807f005d74e
noncomputable def c535trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdfb6aede38cfed8bb78e3dfb62ede38cfedabb78e3000e000a24c0038bb78933f9c002a9db7e7000aa76751a000120c003abb7893
noncomputable def c535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3841579821686) c535trl c535trr
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 951795526) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x57402eabb7176e00280010000), (unpackWindows 10 3 5 0x3dbf00fedfb67f6fcea6fce3f9cea340038000), c535t⟩
theorem c535tll_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tll.values = true := by
  decide +kernel
theorem c535tlr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tlr.values = true := by
  decide +kernel
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2011789536933) c535tll c535tlr (by decide +kernel) c535tll_closed c535tlr_closed
theorem c535trl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535trl.values = true := by
  decide +kernel
theorem c535trr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535trr.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3841579821686) c535trl c535trr (by decide +kernel) c535trl_closed c535trr_closed
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 951795526) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 747979567
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff40fd30f7c3d33f7ffc0007c3c0003c00f3f03c1
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccc333ffbffef0cfc3e33fbc32fff40320ccbcfe
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 1986379587
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x1f3f33fcfff3c3c0003c00c0f30fc
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf33ccff3333c33230f40fd00c8c33
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 5826379587
noncomputable def c538tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xee18000aeb70c90002bad0000045ea74000000220100008bd4804f860002badc75e000a37007781178d43f5e000a3719258000100000000004030c5800010001de0001023bd780028dc
noncomputable def c538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3bdc0afaeb2000e2bebb88fdc0afaeb200017a90e0807c0afaeb2c7702bebac8f860057d49ee18015f527bdc0057d313f70015f4c71dc0057d31000e0022ef40000044382
noncomputable def c538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33286356273) c538tll c538tlr
noncomputable def c538trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3b8e8051c3f3f7a01470fc07e8051c3f000e8bd5e4f0c900005a33e3a01470ffbde8afaee2ee18000162cfde8afaee23e3a2bebb8bb8e8afaee2c77a2bebb880038002793
noncomputable def c538trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x31de80577ebef7a015dfafb8e80577eb01fa015dfacf8e80577eb3f7a015dfafbdc000264701f0045d91cfdc0002647ef7a01470fc003a2f1c3fc770000991cf86000895f
noncomputable def c538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3426981583935) c538trl c538trr
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33968598754) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x8b805745ea00200010000), (unpackWindows 15 3 5 0x1def71de9fbdee3a7c7407ef7b8c7707ee007c6192ee187c300038000), c538t⟩
theorem c538tll_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tll.values = true := by
  decide +kernel
theorem c538tlr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tlr.values = true := by
  decide +kernel
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33286356273) c538tll c538tlr (by decide +kernel) c538tll_closed c538tlr_closed
theorem c538trl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538trl.values = true := by
  decide +kernel
theorem c538trr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538trr.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3426981583935) c538trl c538trr (by decide +kernel) c538trl_closed c538trr_closed
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33968598754) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 8386379587
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0001fcf033c3cf3cfc30f3cc0ff003000003c00fc03c3c
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cff303cccf3033c33230cc0fd30f4f3d00c8f33
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 9666379587
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c1f3f3ffc0007fc0f0f3f000003c00f303f3c
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cf3333ccff300c83320cf4f3d03f4c33
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 12226379587
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3043c1fff3f3cf3f0001ff03f00f303c000000c003c03c3c
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cff33ccccf30c3c33200cc0fd30f4f3d00c8c33
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 14786379587
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcff333fcc3300c833233ccc3d00043c1f3f0000f003c3cfff00fd
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 16066379587
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43c130f7c3df3f3ffc0003c00f0f0001
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffccf33fcccff00c83320ff4ffdfff4c33
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 18626379587
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff40fd30f7c3d33f7ffc0007c3c0003c00f3f03c1
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3ffc3333cc332fff403230ccff3
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 21186379587
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00010ff0cfcf3f0ffcf0f03c0ff03f000003c00f303f3c
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff3fcccf30fcccff30cc0320cc8f3d0f04c3d03f4f33
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 22466379587
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40010f07cfc0003c00f0f3ffc
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcff333fcc330ff40320cc8cf3
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 25026379587
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7ffc00043c133f3cfc0003c00f0f0ffc
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3fcccff0ffccf300c833230cc3f3
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 709587227
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203380010003c000030c3d
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 709587247
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203380010003c000030c3d
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 709587267
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203380010003c000030c3d
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 709587327
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203380010003c000030c3d
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 709587347
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203380010003c000030c3d
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 709587367
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203380010003c000030c3d
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 709587447
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03200380ce0004c010003c0000f0c3d
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 709587467
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c004c3df0f703c0003c0000f0001
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcce30cf0ce30cbc320338cce
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 709587487
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203380010003c0000f0c3d
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 709587527
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330338c333cf430130f40320cf3cc000f3f000003c000300001
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 709587547
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043fcfff0001f0f00fc0003c0000f3cfc
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ce30cccf300c833230f4cfd3ff40ce
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 715987207
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc00e0338c3d0003c000004032
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 8399187207
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0ce30ccc3d0003c000004032
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 21199187207
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3ccc03f0338f3d00c8c330c07cc00007f000003c000300c3d
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 725587207
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccf333cf4032033bcc000043000003c00fc00c3d
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 728787207
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccf333cf403203380010c07f000003c00f300c3d
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 731987227
noncomputable def c564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f7f0130f7c010004c013c07c0cc303cc0cc00000c003c00fc03f0c
noncomputable def c564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf330ccf33333bf0e033bcce0c38c0ef038332fcf40320038f0e
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c564t⟩
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tl.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 1) c564tr.values = true := by
  decide +kernel
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 731987247
noncomputable def c565tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc007f0c0007cc00003c00fc03c0c
noncomputable def c565tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803230c8f3dc304c3df0f7f3d
noncomputable def c565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c565tll c565tlr
noncomputable def c565trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3830e3c38c0e3ccbf32003bc0e
noncomputable def c565trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cfc33333bcce30ccf33
noncomputable def c565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c565trl c565trr
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c565t⟩
theorem c565tll_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tll.values = true := by
  decide +kernel
theorem c565tlr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tlr.values = true := by
  decide +kernel
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c565tll c565tlr (by decide +kernel) c565tll_closed c565tlr_closed
theorem c565trl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565trl.values = true := by
  decide +kernel
theorem c565trr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565trr.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c565trl c565trr (by decide +kernel) c565trl_closed c565trr_closed
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 731987267
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0320c0f7303d000cbf00c00000f0003c0300001
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cf30330c3cfc0ce3cccbf332003383033
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 731987327
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf300c8332033bc0c000400c0003c003030c3d
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 731987347
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3320338c330004c3d0003c00f030032
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 731987367
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cccf30038c0e0338c3d00cbc0c0003c000004332
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 731987427
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf403230f7c3d3cf7c3cfcf3f000003c00f300001
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccccf3333bcce30ccf0efc3bc0e0038c0e0c380ce
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 731987447
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f7f01f307c3d0007c3cfcf3f000003c00f303c01
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3333cfcce0338cce30cc30e3c38c0e0cc800ef03bf0e
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 731987467
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xf9b6e8eb70000f90000a9ec000f9dd1d69ec000f916e8eb70ccdb90005bb50ccdb916edbb500000000000100ccda900000100000f100000508ccdb9b6edbb50
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xa3b9438200000000443820000002b743820000075b743823e66d00b76de53e66d00002da5000070000adc500007dd1d6de53e66dddb76de5
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 8705) c572tll c572tlr
noncomputable def c572trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1f3316e8e6da01f33b6edba36000f900b7474e000f9ddb7474e01f330005ba3600000a3adba1e00000dd1dca1e01f33000006aa01f3316edba36
noncomputable def c572trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7dd1dccd33e66dddb74cbb000070015bcd300007a3adbcd300007000028930000716e8ee6600007b6e8ee663e66d000004833e66d00b74cbb
noncomputable def c572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34306972509914) c572trl c572trr
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1423902) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 5 0xdd1dcb6edb16edba3adb0015b0005bddb7600b76dd1d6ddb7400b74b6e8e16e8e0000a0000200000), (unpackWindows 5 4 5 0xf901f333e66d0000700000), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 3) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 3) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 3) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 8705) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572trl_closed : every (GhostNGram.checkLocal c572M c572S 3) c572trl.values = true := by
  decide +kernel
theorem c572trr_closed : every (GhostNGram.checkLocal c572M c572S 3) c572trr.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 3) c572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34306972509914) c572trl c572trr (by decide +kernel) c572trl_closed c572trr_closed
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 3) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1423902) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 731987487
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc800efcf7c3d3cf40320007c3cfcf3f000003c00f300c3d
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccf3330cfc33fccc0ce3338f0ef03830efc3bcce
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 731987527
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c0ff03f000003c00f303c3c
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc0ce30ccf333cf4032000430130f4332
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 731987547
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccc3333cc0ce00c83320f38cfd0004c3df3f0000f003c3cfff0ffd
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 731987567
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7f3c0007cc00003c00fc03c3c
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc333ccc0ce00c83320c38cce
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 2015187207
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc013c07cc0c300cc000073003c00c000003000f003f00
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c33300ccc333ccc0f20038f3d30f433d00c80ce
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 4575187207
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc8c0320ccf7303d00cf7333d000043cc03f30030c000000f0003c300303d
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330fccccc03330cccf300f0c0cc0cce3333800ce033c8ccf23033b3033
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 9695187207
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d000403d30f4cc00003c00fc03cc0
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cf33303cc3300c80f20338333
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 10975187207
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d0cf7cc0000403d3c03f000000c00f000cc0
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c3333cccc0f033803300c80f20038c33
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 14815187207
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf400130f4cc00003c00fc03cc0
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf3330fcc3300c80f20338333
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 17375187207
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cbf0f2fc0c8033d000c830f23c0f400010c0f7f00000000f0000c303f03d
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33ffccfc033f3c0fff03f0ccfc3033fc0ccf0ce0033830cefc3380333
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 22495187207
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf40fd0004c3d0cf7cc03f03f000003c003303fc0
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcf3330fcf3f0338c3300c80f20fc8333
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 741587247
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcfe30cc0fe30cbc3233fbc3dc004c3df030000f000c0c0004032
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 741587267
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c004c3df0f7c0c0003c003030001
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcfe30cf0fe30cbc3203f8cfe
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 741587327
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3330f403203f8c0c0003c000030001
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 741587427
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203f80010003c0030f0c3d
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 741587447
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc03230f80fe0007c010003c0030f0c3d
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 741587467
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3333fbc3203fbcfef0f400130f4c3c0003c00f0f0032
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 741587487
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cccfe00c80fef3f800130f4c3c0003c00f0f3c3d
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 741587527
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3fc030f3cc00003c00fc003c0
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0fe30ccf3d000430130f4032
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 741587567
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03203f80010003c0030f0c3d
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 744787207
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3300c80fe0004000f000c3d
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 747987207
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc3333fbc3e03fbcfef0cbc3d00c80010003c0030f4c3e
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 757587207
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccf3300c8c3d3cf40fe00043c0ff03f000003c00f300301
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 760787227
noncomputable def c596tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7d20045e9300778117a4c7b5e045e9320d78117a4c835e0001081f4800004200000000040007780004087b5e00010821480000420
noncomputable def c596tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6be88bce171afa000885ca4280022170efa22f385c7d2179de9321485e77a4c01df79de931ed7de77a4c835f79de930efa000885c
noncomputable def c596tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2287071230540) c596tlll c596tllr
noncomputable def c596tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa41a0022ef40038008bbd3bda0022ef5af68008bbd0000000880400022f32013be93bce171afa4ef385ca4293bce1700004ef3201
noncomputable def c596tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1afa00085416bdb3bceef6906cef3bbd3be80021504003cef3bbd3bda8bceef5af6a2f3bbda41a8bceef4ef6cef3bbd
noncomputable def c596tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 976174013) c596tlrl c596tlrr
noncomputable def c596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820219549788) c596tll c596tlr
noncomputable def c596trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x179de678000004438200017990e08000011799e3be93bcd505afa4ef35413be88bcd505afa22f3541a4288bcd50690a4ef3541
noncomputable def c596trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1de0429b4a0d7de779b67d2179de6da1485e779b68520045e6d8077de779b67b5e045e6da0d781179b67d20045e6d9ed7de779b6
noncomputable def c596trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32079182262) c596trll c596trlr
noncomputable def c596trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe8bcde4df485e6a6d2852179a9b48003800279301df79a9b49ed7de6a6d2835e0429b49f48010a6d285200429b4a0d7de6a6d2
noncomputable def c596trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2906cef37aba41a8bcdeacef6cef37ab6bdb3bcdeacef6a2f37ab3bda0021eadaf680087aba41a0021eadaf6a2f37ab
noncomputable def c596trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022310291) c596trrl c596trrr
noncomputable def c596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119433234130) c596trl c596trr
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820182934849) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179dc08bcef345e600200010000), (unpackWindows 13 3 5 0x52146be877d21483e90835ef6bc077d20d6bda77b40038000), c596t⟩
theorem c596tlll_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tlll.values = true := by
  decide +kernel
theorem c596tllr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tllr.values = true := by
  decide +kernel
theorem c596tll_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2287071230540) c596tlll c596tllr (by decide +kernel) c596tlll_closed c596tllr_closed
theorem c596tlrl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tlrl.values = true := by
  decide +kernel
theorem c596tlrr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tlrr.values = true := by
  decide +kernel
theorem c596tlr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 976174013) c596tlrl c596tlrr (by decide +kernel) c596tlrl_closed c596tlrr_closed
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820219549788) c596tll c596tlr (by decide +kernel) c596tll_closed c596tlr_closed
theorem c596trll_closed : every (GhostNGram.checkLocal c596M c596S 2) c596trll.values = true := by
  decide +kernel
theorem c596trlr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596trlr.values = true := by
  decide +kernel
theorem c596trl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32079182262) c596trll c596trlr (by decide +kernel) c596trll_closed c596trlr_closed
theorem c596trrl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596trrl.values = true := by
  decide +kernel
theorem c596trrr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596trrr.values = true := by
  decide +kernel
theorem c596trr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022310291) c596trrl c596trrr (by decide +kernel) c596trrl_closed c596trrr_closed
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119433234130) c596trl c596trr (by decide +kernel) c596trl_closed c596trr_closed
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820182934849) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 760787327
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cf330c0cf030f0cf303fc00003c00fc0000c
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc0fe30ccf333cf403200043c130f4332
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 760787347
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7f0cf333fccf303fc00003c00fc03c0c
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330ccf3333cc33230f4f3d00c80fe
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 760787427
noncomputable def c599tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7d62b6aead2b1ab56d8ac7d62042ead2358810bab48d620001082b1a80088ac0000000040007780004087d620001082b1aa16d8ac
noncomputable def c599tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38008bbd0000000880400022f32010000dbcc804efaa16d8dc01de045eb30077adb7acc3bea0022370efab56d8dc
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428986112692) c599tll c599tlr
noncomputable def c599trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45e67ab1ab56d5c500000110e080005e643823bea85b5716b1aa16d5c5000ed5b6ef4efa80085c5ac6a0021714efab56d5c5
noncomputable def c599trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b6f37938d62b6adb580038002793000e8bcde4c077adab6d601de042db59f58810b6d68d62042db59f58adab6d6
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47937950) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 974576573) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb6dc08bb6f345e6d5b50b6adab021600200010000), (unpackWindows 7 3 5 0x158d4efac6b17d6203bc0038000), c599t⟩
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tll.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlr.values = true := by
  decide +kernel
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428986112692) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trl.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trr.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47937950) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 974576573) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 760787447
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f433fd03f04303dfc0f4fffc00004f0fc00000f0003cff003c1
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc3ff303ff8fffe0c0cc00fe3c3f800320fff7fffd03cc8f3fe
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 2) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 2) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 760787527
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c0ff03f000003c00f303c3c
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff303f8c333cccf3d00c83c1000430130f4332
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 760787547
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40010f07cfc0003c00f0f3ffc
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccc3333cc0fe3ff40320cc83fe
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 3323987207
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf230cb3fd00cbc32f0f703d30f40010003c00c0070fd
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc33f03fccffff83fe3ff8cfeffc80fef3f8c33
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 4603987207
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcb3f23fcbcf2f0c8cf20fcb032f0f4032c004000f00000130f4c32
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc33f0ccccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 5883987207
noncomputable def c605tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb03d30f7c3d00070010000c00f00003d
noncomputable def c605tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fb3f23fcbff233cbcf2f0c80f2c3c83f2
noncomputable def c605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c605tll c605tlr
noncomputable def c605trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33003c033c0ccc33cff8ffe33fbcfe0ffbffe
noncomputable def c605trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf303fc0f033fccf
noncomputable def c605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c605trl c605trr
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c605t⟩
theorem c605tll_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tll.values = true := by
  decide +kernel
theorem c605tlr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tlr.values = true := by
  decide +kernel
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c605tll c605tlr (by decide +kernel) c605tll_closed c605tlr_closed
theorem c605trl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605trl.values = true := by
  decide +kernel
theorem c605trr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605trr.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c605trl c605trr (by decide +kernel) c605trl_closed c605trr_closed
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 17403987207
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3333fcffef3f83fefff80fe0fcbc3e30f4000f00000100c8cfe
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 18683987207
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f83f203f8cfe30f7c3d0003c000004032
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffc333ffbffe30cfc3f
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 767187267
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c8c03e0c0f7303d000c830ccfc330f00c00000f000fc0300001
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfccf0f3fc3cc03f3cc0cc30f3003fbc0fe0c0cf30f3
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 2) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 2) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 767187327
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc3f303f8f3d00c8c33000430c3333f000003c00f300c3d
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 767187367
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3c30ccc0007cc00003c00fc00c0c
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf3303cc0fe00c803e0cf8c33
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 767187527
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcff00cfc0ff3cc00003c00fc003c0
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc333ccc0320c04c3d3cf40fe
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 767187567
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc330fcc03203f83fe3ff00010003c0033f0c3d
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 1986395227
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03230cc0010003c000030c3d
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 1986395327
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c03230cc0010003c000030c3d
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part032
