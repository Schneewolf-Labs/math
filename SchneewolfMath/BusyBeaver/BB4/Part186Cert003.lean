import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part186
noncomputable def c516M : Machine 4 := unpackMachine4 1309215457
noncomputable def c516tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6a5a001535012680054d404a05adeaa1a985eb7aa804a17adeaa00680005aa86a600016aa0066800048c00000000601a9680001806a5e0001231a9816b7aa8
noncomputable def c516tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9352000ded400300b5bc193520001a5400300036954b52000ded52f480002810000000ca04126deb74d4049a5add351a96deb74d433520000a052d48000695
noncomputable def c516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1827129750740) c516tll c516tlr
noncomputable def c516trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x194c0800016b791a4b535bd5b764d4d6f56dd00255bd5b752d480b56dd935202d5b764d4d6f5bc1935202d6f052d4d6f5bc100255bd6f0400900b56dd
noncomputable def c516trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4b5202aa0fe4d480aa83f4b535baa0de4d4d6ea83700255baa0dc126deb752600017ade52812696b75266a5e0015499a9696b75266a5b7add49800300aa837
noncomputable def c516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27514656038) c516trl c516trr
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1293993860033) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x17adcb5bd6f5016a00140018000), (unpackWindows 9 3 5 0x126a5e0935a9680cd935296a40030000), c516t⟩
theorem c516tll_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tll.values = true := by
  decide +kernel
theorem c516tlr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tlr.values = true := by
  decide +kernel
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1827129750740) c516tll c516tlr (by decide +kernel) c516tll_closed c516tlr_closed
theorem c516trl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trl.values = true := by
  decide +kernel
theorem c516trr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516trr.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27514656038) c516trl c516trr (by decide +kernel) c516trl_closed c516trr_closed
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1293993860033) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 2589215457
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3c233380f100c0c3cf0c40fd
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 3869215457
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0c3c0fd03083c2f0c40f100c0c3030f003d
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 7709215457
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f0f13f0c4f3313fcc4333c0fcf0303c000c00c300f0f0f031
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c3cce0cf383fce033f403c23cfc4fff1003f430ce
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 8989215457
noncomputable def c520tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c520tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4031f0c7f31f3f0ffc3cf3f3c33f3ffc
noncomputable def c520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c520tll c520tlr
noncomputable def c520trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfdf0f433dffc403d30f7f3d
noncomputable def c520trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ffce0c3cf0f333bccefff40c20f08fce
noncomputable def c520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c520trl c520trr
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c520t⟩
theorem c520tll_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tll.values = true := by
  decide +kernel
theorem c520tlr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tlr.values = true := by
  decide +kernel
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c520tll c520tlr (by decide +kernel) c520tll_closed c520tlr_closed
theorem c520trl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520trl.values = true := by
  decide +kernel
theorem c520trr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520trr.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c520trl c520trr (by decide +kernel) c520trl_closed c520trr_closed
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 10269215457
noncomputable def c521tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7a5b7542aa0126dd50aa8049a5542aa1e96c150aa8049b0542aa1e968005aa8049a0016aa0066800048c00000000601e9680001807a5e0001231e969550aa8
noncomputable def c521tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1e97c1504d4049f054135012780054d47a5e554135012795504d47a5b755eaa0126dd57aa8049a555eaa1e96c157aa8049b055eaa1e9780054d4
noncomputable def c521tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102006217384) c521tlll c521tllr
noncomputable def c521tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32814bd20001a54127dd574d433520000a052f480002817a5f055d350127c1574d4049f7541351e9795574d4049e555d351e97dd574d4
noncomputable def c521tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12f4aaf57b593d2abd5ed52f4aa157b593d2a855ed40092a157b54bd202d5ed64f480b57b5000c000da552f480037b593d2000ded400900b57b5
noncomputable def c521tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2539533633173) c521tlrl c521tlrr
noncomputable def c521tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102350120148) c521tll c521tlr
noncomputable def c521trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x93d202a9b7400900aa6dd93d2abaaf040092aeabc14bd202a9b764f4aa0abc10024a82af0400900aabc14bd202aaf064f480aabc14bd2a82af052f4aaeabc1
noncomputable def c521trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1e979550526049e5541498000155091a019a0015499e97800552693d2aba9b740092aea6dd93d2a829b740092a0a6dd4bd2aba9b740000065302
noncomputable def c521trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302627133149) c521trll c521trlr
noncomputable def c521trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x415094a00017542528127c1575267a5f755d498127dd575267a5e555d4981279557526049f0541499e97dd50526049f7541499e97c157526
noncomputable def c521trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24f4aaea83f0024abaa0fe4f4aa0a83f0024a82a0fd2f4aaea83f4bd202aa0fe4f480aa83f0001055e5280005d5794a000c02aa0dd2f4aa0a83f
noncomputable def c521trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22378826) c521trrl c521trrr
noncomputable def c521tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102320760102) c521trl c521trr
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2460964789) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbaaf055caabdd5082a055415752a0a015400140018000), (unpackWindows 8 3 5 0x24093de9780cd93d297a40030000), c521t⟩
theorem c521tlll_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tlll.values = true := by
  decide +kernel
theorem c521tllr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tllr.values = true := by
  decide +kernel
theorem c521tll_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102006217384) c521tlll c521tllr (by decide +kernel) c521tlll_closed c521tllr_closed
theorem c521tlrl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tlrl.values = true := by
  decide +kernel
theorem c521tlrr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tlrr.values = true := by
  decide +kernel
theorem c521tlr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2539533633173) c521tlrl c521tlrr (by decide +kernel) c521tlrl_closed c521tlrr_closed
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102350120148) c521tll c521tlr (by decide +kernel) c521tll_closed c521tlr_closed
theorem c521trll_closed : every (GhostNGram.checkLocal c521M c521S 2) c521trll.values = true := by
  decide +kernel
theorem c521trlr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521trlr.values = true := by
  decide +kernel
theorem c521trl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302627133149) c521trll c521trlr (by decide +kernel) c521trll_closed c521trlr_closed
theorem c521trrl_closed : every (GhostNGram.checkLocal c521M c521S 2) c521trrl.values = true := by
  decide +kernel
theorem c521trrr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521trrr.values = true := by
  decide +kernel
theorem c521trr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22378826) c521trrl c521trrr (by decide +kernel) c521trrl_closed c521trrr_closed
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 2) c521tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102320760102) c521trl c521trr (by decide +kernel) c521trl_closed c521trr_closed
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2460964789) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 14109215457
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1f0f4cfcf3f3c31f3c0c3c00c3c3033c3c3c
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcccef33833f3ff7ffd33f7cfd0ff43c2
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 16669215457
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccfccce0cff3c233083c23f080fdc3c703df0c403030c0c3c03c70fd
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 20509215457
noncomputable def c524tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cffc0c3cf0f00f000c3c30fcc3cf0
noncomputable def c524tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c7f3103c4ffc03f0cfcf3f3ffc
noncomputable def c524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c524tll c524tlr
noncomputable def c524trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f4f3dffc4c3df0f7f3d
noncomputable def c524trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fff3833f3cffccefff43c23338fce
noncomputable def c524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c524trl c524trr
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c524t⟩
theorem c524tll_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tll.values = true := by
  decide +kernel
theorem c524tlr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tlr.values = true := by
  decide +kernel
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c524tll c524tlr (by decide +kernel) c524tll_closed c524tlr_closed
theorem c524trl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524trl.values = true := by
  decide +kernel
theorem c524trr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524trr.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c524trl c524trr (by decide +kernel) c524trl_closed c524trr_closed
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 21789215457
noncomputable def c525tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c525tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7f3103c7ffc33f3cfc3ff3c31
noncomputable def c525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c525tll c525tlr
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcfce333bcceff3bffd0ff4ffd33f7c3dfcf40fdf3f43c2
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c525t⟩
theorem c525tll_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tll.values = true := by
  decide +kernel
theorem c525tlr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tlr.values = true := by
  decide +kernel
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c525tll c525tlr (by decide +kernel) c525tll_closed c525tlr_closed
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 23069215457
noncomputable def c526tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7a5e001535012780054d404ae5546aa1e9bc551aa804af1546aa1e9b8005aa804ae0016aa0066800048c00000000601e9680001807a5e0001231e9b9551aa8
noncomputable def c526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x93d2000ded52f480aabc593d20001a5400300036954bd2000ded52f480002810000000ca04127c5514d4049e5545351e97c5514d433520000a052f48000695
noncomputable def c526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2102274626772) c526tll c526tlr
noncomputable def c526trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x194c08000155191a4bd2a8d5f764f4aa357dd0024a8d5f752f480b57dd93d202d5f764f4aa2abc5002402aaf152f4aa2abc50024a8aaf1400900b57dd
noncomputable def c526trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x93d2a8aa2fc0092a2a8bf4bd202aa2fe4f480aa8bf4bd2a8aa2fc127c5515260001154652812795515267a5e0015499e9795515267a5f154549800300aa8b7
noncomputable def c526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27514656038) c526trl c526trr
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2539534330821) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x11544aa8aa2a015400140018000), (unpackWindows 8 3 5 0x24093de9780cd93d297a40030000), c526t⟩
theorem c526tll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tll.values = true := by
  decide +kernel
theorem c526tlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlr.values = true := by
  decide +kernel
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2102274626772) c526tll c526tlr (by decide +kernel) c526tll_closed c526tlr_closed
theorem c526trl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trl.values = true := by
  decide +kernel
theorem c526trr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trr.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27514656038) c526trl c526trr (by decide +kernel) c526trl_closed c526trr_closed
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2539534330821) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 3885215457
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f100f40fd00c7c3100c0c3030f00f1
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fff08cfef3fb3c2030b0c20f08fc2
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 16685215457
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fdc0c7c3100c0c3030f00f1
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fff08cfef3fb3c2330bcc20f08fc2
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 1341215457
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd03c70f130f40fcc3f0c3c00c3c30f0f3c31
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fcfe0f3f3cf3f0bfc2f3f43c2cf08cfe
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 2621215457
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c233f80f100c0c3cf0c40fd
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 7741215457
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c3ffe00f3c03c2003f40cfd0c3f8f3f1003c40cf10fcf0003003cc0303c3c0c4fff1
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 2) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 9021215457
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7c310cc7f31f3f0ffc3cf3f3c33f3ffc
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c532tll c532tlr
noncomputable def c532trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3dffc403df0f7f3d
noncomputable def c532trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fffe0f3cfcf33fbcfefff40c20f08ffe
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532trl.values = true := by
  decide +kernel
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532trr.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 10301215457
noncomputable def c533tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x126c170aac6d5a0016ab01269570aac6d5a55c2ab1b57800048c00000000601b568000180019a00012301268005aac
noncomputable def c533tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d5b75deab1b56c177aac049b75deab1b569577aac049b75c2ab1b56dd70aac049a55deab0126c177aac
noncomputable def c533tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878714157740) c533tlll c533tllr
noncomputable def c533tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24da80abbc1936a000ded6ada80037b5002402aef06ada8000695abd20000a040000003281936a0001a540030003695
noncomputable def c533tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x936a02adb76adaaeebbc1002402adb740092eebbc10024b82ef064daae0bbc1ab6ab82ef064daaeebbc1
noncomputable def c533tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944871873473) c533tlrl c533tlrr
noncomputable def c533tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 881676255873) c533tll c533tlr
noncomputable def c533trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6680055a6ab6abbadb740000065302000055c24680092eeb6dd0024b82db764daae0b6ddab6ab82db764daaeeb6dd
noncomputable def c533trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x49b05c175812695705d66d5a55c1758000417794a000105c25280005d7094a000055de5280005d7794a
noncomputable def c533trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878913996198) c533trll c533trlr
noncomputable def c533trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d5b75dd759b56c1775d6049b75dd759b5695775d6049b75c1759b56dd705d6049a55dd758126c1775d6
noncomputable def c533trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab6a02ae0feadaaeeb837936a02ae0fc0092eeb8370024b82e0de4daae0b837ab6ab82e0de4daaeeb837
noncomputable def c533trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806008887) c533trrl c533trrr
noncomputable def c533tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878714156502) c533trl c533trr
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2944871872221) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbaef05dcabbdd7082e055c1775ae0b015600140018000), (unpackWindows 9 3 5 0x55b5936a0049b57b6ad049a03340030000), c533t⟩
theorem c533tlll_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tlll.values = true := by
  decide +kernel
theorem c533tllr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tllr.values = true := by
  decide +kernel
theorem c533tll_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878714157740) c533tlll c533tllr (by decide +kernel) c533tlll_closed c533tllr_closed
theorem c533tlrl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tlrl.values = true := by
  decide +kernel
theorem c533tlrr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tlrr.values = true := by
  decide +kernel
theorem c533tlr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944871873473) c533tlrl c533tlrr (by decide +kernel) c533tlrl_closed c533tlrr_closed
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 881676255873) c533tll c533tlr (by decide +kernel) c533tll_closed c533tlr_closed
theorem c533trll_closed : every (GhostNGram.checkLocal c533M c533S 2) c533trll.values = true := by
  decide +kernel
theorem c533trlr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533trlr.values = true := by
  decide +kernel
theorem c533trl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878913996198) c533trll c533trlr (by decide +kernel) c533trll_closed c533trlr_closed
theorem c533trrl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533trrl.values = true := by
  decide +kernel
theorem c533trrr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533trrr.values = true := by
  decide +kernel
theorem c533trr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806008887) c533trrl c533trrr (by decide +kernel) c533trrl_closed c533trrr_closed
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878714156502) c533trl c533trr (by decide +kernel) c533trl_closed c533trr_closed
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2944871872221) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 14141215457
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3f3c3103c7c3c00c3c3030f0cfc
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe33f7cfd0f0bcfe
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 15421215457
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3f83c233f83ff33f40f103f7c3c00c0c3cf0c7cfd
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 16701215457
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c233f80f100c0c3cf0c40fd
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 20541215457
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10fc7ffc0ff0ffcf0c7c3c33f03f000c3c3030f3cfc
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33fbcfe0ffcffdfff7cfd03f4cfd0ff43c2
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 21821215457
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7c3dfff3c3103c4cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfef3f83ff3ff7ffd33f7cfd0ff43c2
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 23101215457
noncomputable def c539tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12bc571aacbd6e0016ab012b9571aacbd6e55c6ab2f57800048c00000000602f568000180019a000123012b8005aac
noncomputable def c539tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x900abbc5000c000da5657a80037b5adea000ded657a800069533520000a06af480002810000000ca06b7a8000695
noncomputable def c539tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254450068140) c539tll c539tlr
noncomputable def c539trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x457194a000055c646806680055a6bd5e001569ab7aae2bbc5adea02aef140092e2bbc595eab8aef140000065302
noncomputable def c539trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b7aae2b8dfadea02ae2fc0092e2b8df95eab8ae37c00300ab8b7bd6e55c575812bc5715d6bd6f15c575a57a80ab8bf
noncomputable def c539tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80418903510) c539trl c539trr
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2575504686021) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x115c4ab8ae2b015600140018000), (unpackWindows 9 3 5 0x5eb704af5bd657a8012bd5e03340030000), c539t⟩
theorem c539tll_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tll.values = true := by
  decide +kernel
theorem c539tlr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tlr.values = true := by
  decide +kernel
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254450068140) c539tll c539tlr (by decide +kernel) c539tll_closed c539tlr_closed
theorem c539trl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trl.values = true := by
  decide +kernel
theorem c539trr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539trr.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80418903510) c539trl c539trr (by decide +kernel) c539trl_closed c539trr_closed
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2575504686021) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 415477
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0b3c23f0bcc2f008cc20f080fdc3c703dc0c403030c0c3c03c70fd
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 70815497
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd33c7cf103f40f100c303030f30f1
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff383cecf08fc2ff0b3ce
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 74015497
noncomputable def c542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd000803d33c7cf103f403103c4c3000c303030f30f1
noncomputable def c542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcef00f3cec3383ce3f3bfc2003b3c2c3083c23f080ce
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  decide +kernel
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 102815497
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033ffbffe0f08cfdf3f43fef3c40f133c4c3c00c3030f0f00fd
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 106015497
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fdf00b03d33c7cf103f703103c4c3000c303030f30f1
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef00f3fef3f83fe3ffbfc2f0fb3c2f3083c23f08cfe
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 128415497
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cfc2ff083c2330bcc2cf080fdc3c703dc0c403030c0c3c03c70fd
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 192415497
noncomputable def c546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f100f403100c0c3030f00f1
noncomputable def c546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfc2ff083c2c0080c2c30b3c2
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c546t⟩
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  decide +kernel
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 256415497
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00ffc2cf08fc2000c0fdc3f40f100c0c3cc3c43c2
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 384415497
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0bc0303c403030f00fd
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 448415497
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0bc0303f4cfdf3f40f130f4c3c00c3c30f0f3c3d
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 518815497
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033f08c0e0f0b0fd330b3c2c0f40f1c3c4c3c00c0c30c0c40fd
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 522015497
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f100f403100c0c3030f00f1
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfc230383c2c0080c2c30b3c2
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 525215497
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f1c0f703100c0c3030f00f1
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0ec00f3c23008cc20f08fc2
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 531615497
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c00e3038c0303c40fd00c003c30f03c2
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 534815497
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0303f43c230380f100c0c3030f003d
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 538015497
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ef00c3c200080c200380f100f4c3c00c0c3000c40fd
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 547615497
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f3f43c230f80f103f4c3c00c3c30f0f0cfd
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 550815497
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccfef3f8c3ef3f43c2f0f80fd03c7c3df0f0030f0c0c3cf0c4cfd
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 554015497
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030f00f1
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03ff08c3ef0fb3c2330bcc20f08fc2
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 557215497
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030f08c3e03c403030f00fd
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 566815497
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030f08c3e03c403030f00fd
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 570015497
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e03f80fd00c0c3c03c43c2
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 4416415497
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f100f403100c0c3030f00f1
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cfc2f00c3c2c0080c2c30b3c2
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 8256415497
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03f00c00f03c40fd00c003c30f03c2
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 9536415497
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f43c2f00c0f100c0c3030f003d
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 17216415497
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030f00f1
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fff0bc0330ff3c2330bcc20f08fc2
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 21056415497
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c2f00c0f100c0c3c03f00fd
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 22336415497
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f0bc0303c403030f00fd
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 704415497
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccfdf3f43c2f0f00f100c3c3030f00fd
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 771615497
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcce30cffc2cf08fc2333b0fdc3c40fdf0c4030c0f0c3c03c43c2
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 774815497
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccccef338fc20f0b3c2ff080fdc3c703df0c403030c0c3c03c70fd
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 778015497
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f100f40fd00c7c3100c0c3030f00f1
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cf00e333bccecf08fc2030b0c20f0bfc2
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 787615497
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cf0c7c3c00c3c3030f033c
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f33bc3333cc3c203f4cfdf3f4cce
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 794015497
noncomputable def c573tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x147b33cbb05ede02f2ec0147b25cbb05edec972ec17b8800058c000000006017b78000180019e000163014780bcbb0
noncomputable def c573tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ad20000a057b8b33c5dc7ad20000a057b8b25c5dc052202f17717b880bc5dc0522c971770148b33c5dc
noncomputable def c573tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1629859597232) c573tlll c573tllr
noncomputable def c573tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x299e5e2f400a4b978bd8af72e5e2f400a17978bd8af60001e5400300037958af6000e2f62bd97978bd
noncomputable def c573tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8af65e31f962bde78ccc900285e31f962bdcb8ccc900285e333262bd978ccc900292e3332400a678ccc9
noncomputable def c573tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2387439351997) c573tlrl c573tlrr
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c573tll c573tlr
noncomputable def c573trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6780bc62e33d6001789a9158005e26dc56001789800000653028af72e31f9400a678c7e58af79e31f940007192a1a
noncomputable def c573trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8af65e32518003178c93e00285e32518148b33c62e5ee202f18b8148b25c62e5ee2c9718b97b8b33c62e
noncomputable def c573trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88181818926) c573trll c573trlr
noncomputable def c573trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa457c6679ba915f192e6edc57c64b9b80007192a528af72e3251800a678c9468af79e325180007199a52
noncomputable def c573trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdc57c6677cf715f192df3a457c6677cf7158005df333d6000120f7158000483a45600177ce915f192df3
noncomputable def c573trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3785461702254) c573trrl c573trrr
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2763573574) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2763573221) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xccf192e00bce333c64b3c64b8c2f1800140018000), (unpackWindows 10 3 5 0x22bd80145ee20a44067ee2ba45667ac0030000), c573t⟩
theorem c573tlll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlll.values = true := by
  decide +kernel
theorem c573tllr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tllr.values = true := by
  decide +kernel
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1629859597232) c573tlll c573tllr (by decide +kernel) c573tlll_closed c573tllr_closed
theorem c573tlrl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlrl.values = true := by
  decide +kernel
theorem c573tlrr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlrr.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2387439351997) c573tlrl c573tlrr (by decide +kernel) c573tlrl_closed c573tlrr_closed
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trll.values = true := by
  decide +kernel
theorem c573trlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trlr.values = true := by
  decide +kernel
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88181818926) c573trll c573trlr (by decide +kernel) c573trll_closed c573trlr_closed
theorem c573trrl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trrl.values = true := by
  decide +kernel
theorem c573trrr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trrr.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3785461702254) c573trrl c573trrr (by decide +kernel) c573trrl_closed c573trrr_closed
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2763573574) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2763573221) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 803615497
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3c233fbcfef0c40f100c0c3cf0f00fd
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 806815497
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc330f08cfdf3f4cfef0f7c3103c4c3c00c3c30f0f00fd
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 810015497
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fdc0c7c3100c0c3030f00f1
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfc3e33fbcfecf08fc2330bcc20f0bfc2
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 832415497
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f1c0f703100c0c3030f00f1
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfc2ff083c2f008cc2f30b3c2
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 896415497
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf0bc3303c403030f00fd
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 4864415497
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c403d33f3cfc00c0c3030f0031
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3f0bfc2f0cc3c2c0080c2c30b3c2
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 6144415497
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc0cfc33fff43fd3ff43c203c4cfcf3f3cf000c0cf030f00fd
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 12544415497
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd0f080f10fc40fd3cf0cfc00c00f030f0ffc
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 17664415497
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c703d33f3cfc00c0c3030f3031
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3f0bfc2f0cc3c2f008cc2f30b3c2
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 25344415497
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c43f103f4cfc00c03f030f0ffc
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 1088415497
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333f7cfd0f080f100c0c3cf0f00fd
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 1155615497
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccce30cc0cecf08fc2c33b0fdc3c40fd30f003000f303c03c43c2
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 1158815497
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccef0cf3c2c3f43c23f0b0f1c0f4c3c00c0c3003c40fd
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 1162015497
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c403d03f403100c0c3030f00f1
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf00e333b3c2030b0c20f08fc2
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 1171615497
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfd00f0800f1033c400fd00cf00f3c000c00f300c0f03f3c
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcc33f33cfcc3ff33c0cc30f300f380fce0ff383cf3
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 1187615497
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f08cfef3f80f100c0c3cf0f00fd
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 1190815497
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfef0cc3c233f7cfd33f80f1f0f4c3c00c3c30f0f00fd
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 1194015497
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b03d03f70fdc0c40f100c0c3030f30f1
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0f8cfef3f8fc2f3083c2cf0bfc2
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 2496415497
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0cfc33cc33cf08fc2f0cf0fdc3c40fd30f003000f303c03c43c2
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 8896415497
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0bc3303c40fd0ff4f3c33f0c3c00c03300cf0ffc
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cfffcfc0f33cfcf33fcff0f
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 10176415497
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433df3f00f130f4c3cf0f0cf000c3c30f3c0cfc
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf0f0bc33f03c3fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 16576415497
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fc3c233f7cfdf0cc0f1f0f4c3c00c3c30f0f00fd
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 21696415497
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3c2f0cc0f100c0c3c0ff00fd
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 22976415497
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f103f4cfc00c0c3cf0f3cfc
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fc3c20ff4ffdfff7c33
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 3853215577
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33800f00080c20f080f100f4c3c00c0c3000c40fd
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 16653215577
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f1c0f703100c0c3030f00f1
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0cec33b3c23008cc20f08fc2
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 861215577
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3080fdc3f4cc203c70f100c0c3030f303d
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccc0cecf08fc2ff0b0ce
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 3885215577
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c403d03f403100c0c3030f00f1
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3fb3c2030b0c20f08fc2
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 16685215577
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030f00f1
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fff080fec3fb3c2330bcc20f08fc2
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 3843615597
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0800e03c403030f00fd
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 5312415597
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c3c200080c2000c0f100f4c3c00c0c3000c40fd
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 5952415597
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3030f00f1
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cfc233083c2cf08033
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 18112415597
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00803d03f70fd00c40f100c0c3030f30f1
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fcfc2c3083c2cf0bfc2
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 18304415597
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc0fd00c0c3c03c43c2
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 18752415597
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b03d03f70fdc0c40f100c0c3030f30f1
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff0ccc3f03fcfc2f3083c2cf0bfc2
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 18944415597
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc3303f43c2f3f003030f0cfc03c4c3f
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 67623297
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce000f3c2c3f43c23f0b0f130f7c3100c300c03c40fd
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 131623297
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f1c3c403d00c4c3100c000cc033c31
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cec338cce0f0b3c2c3f40c2c308fc2
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 195623297
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f40f1c3c403d00c4c3100c000cc033c31
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cec338cce0f0b3c200080c2c308fc2
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 259623297
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce000f3c2c3f43c23f0b0f130f7c3100c300c03c40fd
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 451623297
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d03c70f100f703130c700c00c000c00c7c31
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce000cfc2033b0ce33083c2c3f40c2c30b3c2
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 515623297
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f40f1c3c403d00c4c3100c000cc033c31
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce000cfc2033b0cec3083c2000b002030b3c2
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 707623297
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3338033cf0b0fd0f08fc230f40f1c3c700c00c0c30f0c40fd
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 771623297
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f1c3c4c3100c000cc033c31
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0ce3338fc2c3f43c2cf080ce
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 835623297
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f1c3c703dc0c4c3100c000cc033c31
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc0cec338cce0f0b3c2c3f4c023308fc2
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 899623297
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4c3d03f40f100c300cf0c70f1
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc03330ccccecf08fc2ff0bcce
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 1091623297
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce00cf3c2c3f43c23f0b0f130f7c3100c300c03c40fd
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 1155623297
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70f100f4c3d30c7c3100c000cc0300f1
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33033b0ce333b3c2030b0c20f08fc2
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 259623397
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03000f0033f083c2cf08cce03f70f130f7c3100c300c03c70fd
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 387623397
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300c0fd0f08ccef0c40f100c000cc030c3d
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 899623397
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cc3c2333bcce03c4c3d00c300cf0c40fd
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 131623497
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f1c3c703dc0c4c3100c003cc0f3c31
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03033b0ce333b3c2c3f4cc20f08fc2
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 195623497
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f40f1c3c403d00c4c3100c003cc0f3c31
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0cec338cce0f0b3c2c0080c2c308fc2
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 259623497
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03000f0033f083c2cf08cce03f70f130f7c3100c303c03c70fd
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 387623497
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3338c03cf0b0fd0f08fc230f40f1c3c703c00c003cf0c40fd
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 451623497
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f4c3100c003cc0f3c31
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc03033b0ce333b3c203f70fd0f08fc2
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 515623497
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc03c038cce3f083c2cf0800e03f70f130f7c3100c303c03c70fd
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 707623497
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4c3df0f7c3100c3c30c0f00f1
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33ff08ccef33b3c233f7cfd0f08fc2
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 771623497
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce30cf3c2c3f43c23f0b0f130f7c3100c303c03c40fd
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 835623497
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c703d30f4c31f0c703c00c003cc0c40f1
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce30cc0cec338ccecf08fc2330bcc20f0bfc2
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 899623497
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfcce30cffc2cf08fc2333b0fd30f40fd03c4030c0f3c31c3c43c2
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 1091623497
noncomputable def c635t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce30cf3c2c3f43c23f0b0f130f7c3100c303c03c40fd
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c635t⟩
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  decide +kernel
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 1155623497
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0ce3338fc20f0b3c203380fdc3c4c3df0c403000f303c03c70fd
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 387623597
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c4fcf1003c4cffc3c0c4f0f1333f00f3c303f0c03c000c0033000cf0c3fc
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0c3fc30c30c33ce0ff380cc300f0800fd033f4333d3ffc4303d0fcf430ce
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 1293223217
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333b00f0f0b3c23f08c3d03f40f100c3c31c3c70fd
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 3853223217
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f403d30f40fdf0c40f100c003130c70f1
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03f0ce333800fcf08fc2030b0c20f080ce
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 5197223217
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03cfc20f0b3c23338c3d03f40f100c3c31c3c70fd
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 5837223217
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf00f3f083c2cf08cce03f70f130f7c3100c0c3003c70fd
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 14093223217
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccec0ff3c2c3f43c23f0b0f130f7c3100c0c3003c40fd
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 16653223217
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703d30f40fdf0c40f100c303130c70f1
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc338cce00fcfc233083c2cf080ce
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 17997223217
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c23f0b0fd30f40fd0f0b0f133c7c3100c303003c7cf1
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff00f03f30fcfceff383ce333bccecf38c03
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 18637223217
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30f7c3d03f40f100c3c30f0c70f1
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce30ccfc2f3f43c2cf0bfc2
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 83623297
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3030c0fd0f08ccef0c40f100c000c0c30c3d
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 595623297
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333d0c0f43c3d3cfc4f0f13f3c4fff13fcc4fc313ccc40f0c000c0030c3c0c400f1
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc30330c03c303c0c0c0300c0c00c30ff383cce0cf3803c2003f40cfd0c3380003
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 723623297
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c430c00c0c30303330c
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccccec0cf3c203f70fd0f08fc2
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 1235623297
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc03c20c33800f3003c4303d000c0030c3c0c400fd
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 2) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 83623397
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf13cfc400f13c3c40cf100c300f0c000c0033003cc0f031
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c30ce0cf383fce003f40cfd0c0f4333d0fcf403c2
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part186
