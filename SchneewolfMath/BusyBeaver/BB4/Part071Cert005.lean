import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c507M : Machine 4 := unpackMachine4 17664775207
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33d0c008003100cc4033d033003cc00000030c0cc3033cc0
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfcc033000fcc03f033083cc20030830c2cc30b3cc2
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 17693583207
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0800c203cf430020cc080031033c433c00000030c00ff00033d
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc0cff33fcc003f030fcc0f3333cc3f0e0c038330e300ccc3f3
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 2) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 2) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 17725583207
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc0cff300cc303e0ccf8003f00308033d0c00800310000030c0033c403c2
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 2) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 17664791207
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc230cf43002cc00800310000030c0cc300033d
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f000fcc03f00cff3cc2cc3080cc20f308c033
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 2) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 17690399207
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x66c37550a019b07724a80005445302000cebc36d40000045302019a000142800000022810001ba88a040668009828000000004000004375100019b075e1200030130db5
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3364983afcccd95e0ebf30001786ea6ccd5261bcd73355786f35c0030002697000dba89a5daacbaf076e3355783b999aac813076e3354000120c000261ba9b
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 881850379878) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbc36986e0ebc37575e004c2f07260e0013ba880010000), (unpackWindows 4 3 5 0x19a66a80030000), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 881850379878) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 17699999207
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ece812abc500000114c080006ea2281000c04cb6f5ecc812abc5019e00264c19988009548000000004000004b75100676200254a00000002281
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcf62557ee733d8955fbdc0036ea27970000996ea6ccf6265bcd77b3204ca3b8cf60000483019e0001828067cb7560a7b3a04aa3780030002797
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88363778) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4cb72dd4099012a0013ba880010000), (unpackWindows 6 3 5 0x1ecebd99019e67b00030000), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 2) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88363778) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 17703199207
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1915215cc0a0000170851808019100000c0a31f4c00092d44c7d900024f2d00018025485140000002146026db6400003c540000000085010000215c21404019100025430000000000080000005215c2006db4c00001405f6d300001d25
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1131f0093db676db6c000f6d9df6db0003db6731f6c001d6d3c0006857091170000095215c6c644c25485f5f191300000240df6db0000137644c7c02544e19f6db0001594e31f6c00094cf9b6db0001594e44c7c024b6538000600009117
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482526690808638) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x95215215c02540002615c2000080000), (unpackWindows 8 3 6 0x44c7cc7db7db6db6db00644644c000180000), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482526690808638) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 17722399207
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19b07fe4a9b2c8130bbe00015114c08066800050a019b0ed542800076a2281000c04c3ad406680098280000000040000043b510000000008a040000045302
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcd9260fcff3364985f3fc00376a269700009876a6ccd5261ddd76ab604c1fd8cd500004836cb204c2f78cd92617fe63354983ffb80030002697
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27584887114) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x261d4c2f0ed4098260f0013da880010000), (unpackWindows 5 3 5 0x19b2019a66a80030000), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27584887114) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 17725599207
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19b0ccd428000004530200013114c08066800050a00000008a040006662281000000004000004333100019a00260a00030130cb5
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcd52615def0000986666ccd52619bcf3354983f77c00300026976ab604c2b59aab81307e63354000120c0036662697
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1833281194686) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x98661998130001399880010000), (unpackWindows 4 3 5 0x19a66a80030000), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1833281194686) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 17731847327
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c020ffc430020f3c40c310c3c433f103f300ccc00f300f00000000300003300031
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c3f30fccc0f3333cccff330cccc033330cc03ce0fc0800c203f38cf33
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 17731847387
noncomputable def c517tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3000cc03030cfc000030030c33300cf0030300cc0000000c00030c00c3c0
noncomputable def c517tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc430020f3c430f1033c433f10fcc43c310ccc4003100f300fcc0c0c400f1
noncomputable def c517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c517tll c517tlr
noncomputable def c517trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc03300f3800ce033380fce0cc38300e0f03800c20cc083f0200f083f0e
noncomputable def c517trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc003f30fcccff3030fccf33303ccc333330cc033303cccccf3
noncomputable def c517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3123) c517trl c517trr
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c517t⟩
theorem c517tll_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tll.values = true := by
  decide +kernel
theorem c517tlr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tlr.values = true := by
  decide +kernel
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c517tll c517tlr (by decide +kernel) c517tll_closed c517tlr_closed
theorem c517trl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trl.values = true := by
  decide +kernel
theorem c517trr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517trr.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3123) c517trl c517trr (by decide +kernel) c517trl_closed c517trr_closed
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 2) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 17731847487
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30bcf1300bc0200c703100000fcc3f0cf1
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff03300ff03fcf38fce330bcc20f3bfce
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 17731847527
noncomputable def c519tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf30f3c00cf0003cc00f3033c00f000cc03330000c000000c00030300c3c0
noncomputable def c519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f310c3c40f310ccc733310fcc43031cc0c70cfcc03f00cfc000c40331
noncomputable def c519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c519tll c519tlr
noncomputable def c519trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc3800cecc03833c2ccf0b330e0f30b30c20330800c20c00b30020c30b3cc2
noncomputable def c519trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0ff333fc0f3f00cfcc33f33cfcc033000fc03ce03338ccce30f38c03f
noncomputable def c519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c519trl c519trr
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c519t⟩
theorem c519tll_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tll.values = true := by
  decide +kernel
theorem c519tlr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tlr.values = true := by
  decide +kernel
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c519tll c519tlr (by decide +kernel) c519tll_closed c519tlr_closed
theorem c519trl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519trl.values = true := by
  decide +kernel
theorem c519trr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519trr.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c519trl c519trr (by decide +kernel) c519trl_closed c519trr_closed
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 17735095207
noncomputable def c520tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3331c3c4031c0c4c310c0330000030003000f00
noncomputable def c520tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd30080cdc3343cdc03430dcfc4ff1003730d
noncomputable def c520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c520tll c520tlr
noncomputable def c520trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cecf380cec338cce3f08c0e030b0c23308f0e
noncomputable def c520trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc33fccff0ffcfcc03fc0cf333c3cf03f
noncomputable def c520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c520trl c520trr
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c520t⟩
theorem c520tll_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tll.values = true := by
  decide +kernel
theorem c520tlr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tlr.values = true := by
  decide +kernel
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c520tll c520tlr (by decide +kernel) c520tll_closed c520tlr_closed
theorem c520trl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520trl.values = true := by
  decide +kernel
theorem c520trr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520trr.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c520trl c520trr (by decide +kernel) c520trl_closed c520trr_closed
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 17735175207
noncomputable def c521tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f3100c70310cc43c0cf030c000000c03300fc0
noncomputable def c521tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff733d03f70fd00f703d33c73f13fc433d
noncomputable def c521tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c521tll c521tlr
noncomputable def c521trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0f38f0e033b0ce3308fc23c080c2c308c0e
noncomputable def c521trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33fc3cf3f33f3b033cccc03f
noncomputable def c521tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c521trl c521trr
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c521t⟩
theorem c521tll_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tll.values = true := by
  decide +kernel
theorem c521tlr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tlr.values = true := by
  decide +kernel
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c521tll c521tlr (by decide +kernel) c521tll_closed c521tlr_closed
theorem c521trl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521trl.values = true := by
  decide +kernel
theorem c521trr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521trr.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c521trl c521trr (by decide +kernel) c521trl_closed c521trr_closed
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 17747847207
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc083ff10c0083c02030c430f1000000f00000c43cf1
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f30fcccff3000fccc3300f380fce300cccf33
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 2) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 17751095207
noncomputable def c523tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3130c4331ccc403100030003003031
noncomputable def c523tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23008f02030830d3fc400dc03730d
noncomputable def c523tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c523tll c523tlr
noncomputable def c523trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce33383cecf380ce3f08c0e3c3b0ce
noncomputable def c523trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc03fcccf0f3cfcf03f
noncomputable def c523tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c523trl c523trr
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c523t⟩
theorem c523tll_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tll.values = true := by
  decide +kernel
theorem c523tlr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tlr.values = true := by
  decide +kernel
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c523tll c523tlr (by decide +kernel) c523tll_closed c523tlr_closed
theorem c523trl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523trl.values = true := by
  decide +kernel
theorem c523trr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523trr.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c523trl c523trr (by decide +kernel) c523trl_closed c523trr_closed
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 17751175207
noncomputable def c524tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31c0c4331ccc4cc000000c0c300031
noncomputable def c524tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23008f02030833d3fc403dc0f733d
noncomputable def c524tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c524tll c524tlr
noncomputable def c524trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce33383cecf380ce3f08c0e3c3b0ce
noncomputable def c524trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc03fcccf0f3cfcf03f
noncomputable def c524tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c524trl c524trr
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c524t⟩
theorem c524tll_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tll.values = true := by
  decide +kernel
theorem c524tlr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tlr.values = true := by
  decide +kernel
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c524tll c524tlr (by decide +kernel) c524tll_closed c524tlr_closed
theorem c524trl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524trl.values = true := by
  decide +kernel
theorem c524trr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524trr.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c524trl c524trr (by decide +kernel) c524trl_closed c524trr_closed
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 17757447207
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0383f020030803c2033c43ff10000000310c3c43002
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fc003f030fc00ff03cccc3f300f380fce300cccff3
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 17763847227
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0cc03f0ffb0c2330b3fe300b03133c4ccc000300c00c40c2
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 17763847287
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fcff8cc20ffb0330308cf130080310000cccc0c70c2
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 17763847327
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c020ffc430020f3c400310c3c433f10cf3030cc0f330030c000000c0003c303fcc
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c3f30fccc0f3333cccff330cccc033330cc03fe0fc0800c203ff8cf33
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 2) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 2) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 17763847387
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cff0330ffb3fe00ff0c230080c2c0c4000333003133c4cc2
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 17763847487
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fc0cc03f3ff80c20ffbffe3008cf1f3c7cfc0000cfc00c7c02
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 17763847567
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03083fec0cccf10000cfc00c4c02
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 17779847227
noncomputable def c532tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x85014ca800009691064ca0094607461328025181d0a81a00001e240000000000802069e000002000000095e3506132a02578d438
noncomputable def c532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x64c00002828000000214602000023505180864ca5e350d810064c00095ca60393000257292a068000235e584ca5e350d81
noncomputable def c532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1580532993) c532tll c532tlr
noncomputable def c532trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4ca80008d39a936132578ca524ca7400094578a80e0095e34e0064e350d60a936138d43582a0001802578d3801932578ca52
noncomputable def c532trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x613280257763d84d85e351337193280257763ca80e00009337393280000240c0006000093170001978d44c5c64d85e351337
noncomputable def c532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110818746173699) c532trl c532trr
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 566879848499722) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x2578c02575e3500009000080000), (unpackWindows 12 3 6 0x4ca80a81a6136064d84d84e03930064ca80e6132864ca000180000), c532t⟩
theorem c532tll_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tll.values = true := by
  decide +kernel
theorem c532tlr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tlr.values = true := by
  decide +kernel
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1580532993) c532tll c532tlr (by decide +kernel) c532tll_closed c532tlr_closed
theorem c532trl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trl.values = true := by
  decide +kernel
theorem c532trr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532trr.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110818746173699) c532trl c532trr (by decide +kernel) c532trl_closed c532trr_closed
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 566879848499722) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 17779847267
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x68800050a00000114c08000764530201a29bb2aa400057b228101a20026aa4068b2ecaa93455765d9a0d155d8fd64345404dd9a000032bd9180000000040000026bd918345404bf5900000002281
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x345404d73dcd155d95cf7000c000a25e2acb2ec7d63454000120c00357b28978ab20025f58068a6bd54a01a2caf55280030135ec68ab49bb2efa2ad32ecbbe000d7657b1a2aca6ec7d6
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382901582782) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x657a9af6ecb8137bb2a04d6bd932ec4dd800240010000), (unpackWindows 4 3 5 0x1a268a80030000), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382901582782) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 17779847287
noncomputable def c534tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x178541405329e25784c78000000002140584ca00945e6c000000000080000002578541819328025179b1329e00075e6c
noncomputable def c534tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x29e6c000074980000854146020064c00002829e79b000006020064c00095ca464ca5e130f7961329784c3de4000000214602
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 536127882811161) c534tll c534tlr
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x6132802576e1ca79e00001b771932802576e1d84d85e13133f0001978544c5c64d85e13133f4ca7800096d1c64ca0000090329e78025785b9e6c6000009030064c95e12949361384c3d82a4d84c95e128c800060095e14e4ca6c00094578000600009317
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1733099247658) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x95e10095d78545e1300009000080000), (unpackWindows 11 3 6 0xa79e4ca79e79b6136064d84d84c01936132864ca000180000), c534t⟩
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tll.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tlr.values = true := by
  decide +kernel
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 536127882811161) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1733099247658) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 17779847347
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x114c080006605302019e00266a4067a5b69a9019f66da6a4cf536cdb5400000008a040005a7981800000000400000267981833d404b6d500004f30281
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x33d404ceb9ccf536d3ae733d4000120c0030002797000d3cc1e5deaa80096ce7aaa96d9b38067a679542000c04cf2f800336d3cbe019f69e5509eaad9b66ce
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783070986) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb4f299e6cdb25b66da604ce79836cd025a00240010000), (unpackWindows 4 3 5 0x19e67a80030000), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783070986) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 17779847367
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0800c20330833020ffc430020fc0830f1000c40f3130f30000003f00c0cc33f3033f1
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff303fcc3ff000fcc3f333fcc0f3f300cc0ffecfff803fecc0fb30feccff8c0f3
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 17779847467
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330833c20c3c4300200308cffc000c4c0fc000000fc030ff00f31
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc003f03cfcc0ffccffb3ffecc0fb30fe00ff8c033
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 2) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 17779847487
noncomputable def c538tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36dda6bd6ec8ab600677736dd8019ddc8ab69af5bb15b6812fddc0000000040000026bd918345404bf771bb6812fddc
noncomputable def c538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56ee0003298000764530201a2000142b7bb800030200015ec8a077bb8009a9901a20026aa40000045302
noncomputable def c538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c538tll c538tlr
noncomputable def c538trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3454000120dbbd8135ededdcc000120f6db80097d6000c04d7b18068a6bd54a8aae0025f595bd8135ede
noncomputable def c538trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6eda04d6fdcd150135bf756da04d6fdd5bd8000be7000d5eca25e2ad8009bbfdb760026efdbbd8000be7
noncomputable def c538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805316759) c538trl c538trr
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1905757523110) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x135e8135af6400240010000), (unpackWindows 11 3 5 0xdded5bdedbb8ab7bddc068b76d56da68a80030000), c538t⟩
theorem c538tll_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tll.values = true := by
  decide +kernel
theorem c538tlr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tlr.values = true := by
  decide +kernel
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c538tll c538tlr (by decide +kernel) c538tll_closed c538tlr_closed
theorem c538trl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538trl.values = true := by
  decide +kernel
theorem c538trr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538trr.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805316759) c538trl c538trr (by decide +kernel) c538trl_closed c538trr_closed
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1905757523110) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 17779847547
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc2033083ff10c3c433f10c008cffc000c4c0fc000000fc030ff00f31
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffc0f3f300cc003f303ff33fe03ffb30fe0ff0b303e00ffb3ffe
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 17779847567
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330833c20c3c4300200308cffc000c4c0fc000000fc030ff00f31
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc003f03cfcc0ffccffb3ffecc0fb30fe00ff8c033
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 17783095207
noncomputable def c541tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf10fc4031c0c4c310c0330000030003000f00
noncomputable def c541tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b3cd3008f0203370cd3fc400dc0343cd
noncomputable def c541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c541tll c541tlr
noncomputable def c541trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe3ffb0fe33f83fe30f8f3e0f0b3c23f080fe
noncomputable def c541trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fcccf0f3cfcc33f
noncomputable def c541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c541trl c541trr
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c541t⟩
theorem c541tll_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tll.values = true := by
  decide +kernel
theorem c541tlr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tlr.values = true := by
  decide +kernel
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c541tll c541tlr (by decide +kernel) c541tll_closed c541tlr_closed
theorem c541trl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541trl.values = true := by
  decide +kernel
theorem c541trr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541trr.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c541trl c541trr (by decide +kernel) c541trl_closed c541trr_closed
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 17783175207
noncomputable def c542tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f3100c70310cc43c0cf030c000000c03300fc0
noncomputable def c542tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c080c20ff73fd300b33d03f4ff10fc73f10cf70fd
noncomputable def c542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c542tll c542tlr
noncomputable def c542trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8ffec3f8cfe0ff8c3e3cfb3c233083c23f080fe
noncomputable def c542trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03fcccf0f3cfcc33f
noncomputable def c542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c542trl c542trr
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c542t⟩
theorem c542tll_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tll.values = true := by
  decide +kernel
theorem c542tlr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tlr.values = true := by
  decide +kernel
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c542tll c542tlr (by decide +kernel) c542tll_closed c542tlr_closed
theorem c542trl_closed : every (GhostNGram.checkLocal c542M c542S 1) c542trl.values = true := by
  decide +kernel
theorem c542trr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542trr.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 1) c542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c542trl c542trr (by decide +kernel) c542trl_closed c542trr_closed
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 17789447207
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03ff0330ff8ffe0fccc3e03083c20fc400000c4cf13008cfe
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 17859847247
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0fc3ff33ccccec0cc03fc308c020308031000300cc0c4cc2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 17859847447
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c230c4c020308031000003cc0f3031
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03f0fff033033b0ce3338cf3
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 17863055207
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0fc3ff33ccccec0cc03fc308c02030b0310000031c034cc2
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 17863095207
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3ff333b03333cf00d30080310000c0000340c2
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 17863135207
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30b03d300b0310000c0000c403d
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03f0ffccf33308ccec0cc03f
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 17863175207
noncomputable def c549tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc70310cc73313300fc000000c0c300031
noncomputable def c549tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b3fd3008f020cf733dcfc403dc0f70fd
noncomputable def c549tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c549tll c549tlr
noncomputable def c549trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccccce3f3b0333c380ce3308fc2303b0ce
noncomputable def c549trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff33fc3fc3ff00ff03f33cf3f33fcc33f
noncomputable def c549tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c549trl c549trr
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c549t⟩
theorem c549tll_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tll.values = true := by
  decide +kernel
theorem c549tlr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tlr.values = true := by
  decide +kernel
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c549tll c549tlr (by decide +kernel) c549tll_closed c549tlr_closed
theorem c549trl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trl.values = true := by
  decide +kernel
theorem c549trr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549trr.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c549trl c549trr (by decide +kernel) c549trl_closed c549trr_closed
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 17875847227
noncomputable def c550tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3300c0c303c00000300030000c
noncomputable def c550tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33080c2c308c02c0c4331ccc4f02
noncomputable def c550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c550tll c550tlr
noncomputable def c550trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf333c3ccfce3038f0e333b033
noncomputable def c550trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc33f3fcc03fc0ff33f
noncomputable def c550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c550trl c550trr
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c550t⟩
theorem c550tll_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tll.values = true := by
  decide +kernel
theorem c550tlr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tlr.values = true := by
  decide +kernel
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c550tll c550tlr (by decide +kernel) c550tll_closed c550tlr_closed
theorem c550trl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trl.values = true := by
  decide +kernel
theorem c550trr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550trr.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c550trl c550trr (by decide +kernel) c550trl_closed c550trr_closed
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 17875847327
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0330cf383fce0c3383f02003083cce0f00800310c008030c000000c0003c303302
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff000fccff30ffcc0c3f30fccccf30f3ccc0f330ccccf330c3cc33f3
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 2) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 2) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 17875847347
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0330cf383fce0c3383f02003083cce0f0080c310c0080f0c00000030c000c43302
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc0fff000fccff30ffcc0c3f30fccccf30f3ccc0f330ccccf330c3cc33f3
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 17875847367
noncomputable def c553tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300200c7031000830c000000cc03330c
noncomputable def c553tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338c0e3c38cc23c080c2c308fc2
noncomputable def c553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c553tll c553tlr
noncomputable def c553trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0f333cf33300cf0330ccc0f3
noncomputable def c553trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc33f3fcc03fc0ff33f
noncomputable def c553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c553trl c553trr
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c553t⟩
theorem c553tll_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tll.values = true := by
  decide +kernel
theorem c553tlr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tlr.values = true := by
  decide +kernel
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c553tll c553tlr (by decide +kernel) c553tll_closed c553tlr_closed
theorem c553trl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553trl.values = true := by
  decide +kernel
theorem c553trr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553trr.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c553trl c553trr (by decide +kernel) c553trl_closed c553trr_closed
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 17875847447
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33800c20c3383c020ffc430020fc083cf1030c430f103cf0000003c00033c000c433f1
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff030fc03ff0ffccc3f333fcc003f0c3cccc3333ccc3fce0cf380fce300cc3cf3
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 17875847547
noncomputable def c555tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00800f1033c4300200cf00f3c00000003c030f00031
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cce0cc383f0e0c338300e0fc0800c200f083c0e
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c555tll c555tlr
noncomputable def c555trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf3303cc30f3333ccc3330ff38c033330cccf33
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff003fc0cff00ffc003f0cfcccff30ffcc0c3f
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c555t⟩
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 17875847567
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0e3f08c0ec308f020308cc2c0c733c00c703c000003c0cf0c02
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffccff03f0cff0ff3fcccf3cfcf3333f3b033c3cc03f
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 17879095207
noncomputable def c557tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3130c4331ccc403100030003003031
noncomputable def c557tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2030b0c23308c02c03430dcc34f02
noncomputable def c557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c557tll c557tlr
noncomputable def c557trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0cf333c3cccce3c380cec338fce
noncomputable def c557trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc33f3fcc03fc0ff33f
noncomputable def c557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c557trl c557trr
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c557t⟩
theorem c557tll_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tll.values = true := by
  decide +kernel
theorem c557tlr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tlr.values = true := by
  decide +kernel
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c557tll c557tlr (by decide +kernel) c557tll_closed c557tlr_closed
theorem c557trl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557trl.values = true := by
  decide +kernel
theorem c557trr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557trr.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c557trl c557trr (by decide +kernel) c557trl_closed c557trr_closed
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 17879175207
noncomputable def c558tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31c0c4331ccc4cc000000c0c300031
noncomputable def c558tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2030b0c23308c02c0f433dccf4f02
noncomputable def c558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c558tll c558tlr
noncomputable def c558trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3c0cf333c3cccce3c380cec338fce
noncomputable def c558trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffc33f3fcc03fc0ff33f
noncomputable def c558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c558trl c558trr
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c558t⟩
theorem c558tll_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tll.values = true := by
  decide +kernel
theorem c558tlr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tlr.values = true := by
  decide +kernel
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c558tll c558tlr (by decide +kernel) c558tll_closed c558tlr_closed
theorem c558trl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trl.values = true := by
  decide +kernel
theorem c558trr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558trr.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c558trl c558trr (by decide +kernel) c558trl_closed c558trr_closed
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 17891847227
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc230c7c31300bc0c00030003030031
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff00fc3ff3ffccf333fbcfec0cfcf3
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 17891847247
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fb0c2330bcc2c0c4c020003c0c00c40c2
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffc03fc0cccf3f3cf03f
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 17891847287
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff00fccf3f3cc3fff3f80c233f80310003c0c300b033
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 17891847327
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3ff33fb03333cc0313008c0c000000cf0300c2
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 17891847387
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f80c233f8c020003c0c00c7c02
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3f33cfcf300ffc3f
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 17891847447
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3cf03333cc03f33f8c0203080310003c3cf0c7cfe
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 17891847467
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3cf03333cc03f33fbc0203080310003c3c300bcfe
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 17891847567
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff03333cc03f30080c20003c3c00c4cfe
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 17895055207
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc23037c0d3008c31000300000c7c31
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff00fc3ff3ffccf333fbcfec0cfcf3
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 17895135207
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcf3c0cccf300fccfe30080c230f4000f000031f0f7cfe
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 17907847227
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3ff33fb03333cc03130080cc000000c0f300c2
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 17907847267
noncomputable def c570tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x600025d7a30000018000964c7800644a01931931e0019128c64c64c7800644a31930f79b0019128000075e6c000000000000080000000193158521800644a01930f79b0019128000064c78
noncomputable def c570tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x644a6c000001d260000005614851808000000964c546020001910000002828000645931931529000000315852140400000002593151900019100064c54a4000000000214602
noncomputable def c570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 34049) c570tll c570tlr
noncomputable def c570trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x644a7800000197619129b00064c3d58644a6d931930f560001a30000097578000018c64c5614619129e00064c64f8644a7993193193e0000060193158518000645931584a4a
noncomputable def c570trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x19128c64c55b8700000600964c455c019128000025b6700644a0193156e1c00064400002572b00644a000000240c000018000009117000006315852445c00001800095e347
noncomputable def c570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 113799453628790) c570trl c570trr
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 110226050533938) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 6 0x64c56131931901931900025900001931931501931531585264c64c00964c00064c000009000002000000), (unpackWindows 4 4 6 0x19100644a000006000000), c570t⟩
theorem c570tll_closed : every (GhostNGram.checkLocal c570M c570S 3) c570tll.values = true := by
  decide +kernel
theorem c570tlr_closed : every (GhostNGram.checkLocal c570M c570S 3) c570tlr.values = true := by
  decide +kernel
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 3) c570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 34049) c570tll c570tlr (by decide +kernel) c570tll_closed c570tlr_closed
theorem c570trl_closed : every (GhostNGram.checkLocal c570M c570S 3) c570trl.values = true := by
  decide +kernel
theorem c570trr_closed : every (GhostNGram.checkLocal c570M c570S 3) c570trr.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 3) c570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 113799453628790) c570trl c570trr (by decide +kernel) c570trl_closed c570trr_closed
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 3) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 110226050533938) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 17907847327
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfe0cff800c20f0083f020c3f80031030c403cc000000f0003f303002
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff0ffcc003f030fc3cf330fcccf33300cccc330c3cccff3
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 17907847347
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x96dc5464644c0096dc840000000021404000055f4850119129b70f7190644c0006dc64000000000080000007157d21819128f70f719000060096dc84
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x19b7157d18019100000a0a44c6400006c9800063dc55f46000000085180800007d2146020064406dc54c4019125b7153144c640000180800006dc54602
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1724177126697) c572tll c572tlr
noncomputable def c572trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x180002445c01910096cc72319180000240c644a000009030068400096d79132100025b5e44a65c3dc3d59129901b70f5644a6496dc3d5801910006cc72
noncomputable def c572trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x19129b71565fc644c0000196f19130000965bc644a3dc5597f0001806dc455c000625b7115744c6400095c6c01910002572b000180257851c644c0095e167
noncomputable def c572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 27211895063) c572trl c572trr
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1724183464522) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x7157c96dc01b71c3dc0096c001b6dc54f71555f49b70f3dc3c0009000080000), (unpackWindows 6 3 6 0x44c64019119130644a000180000), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1724177126697) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572trl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trl.values = true := by
  decide +kernel
theorem c572trr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trr.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 27211895063) c572trl c572trr (by decide +kernel) c572trl_closed c572trr_closed
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1724183464522) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 17907847367
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc3ff33cf03303cc3f333f8302030803100003cc3008ffe
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 17907847547
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03ff03333f8ffe33cc3c230080c200c400003f03fc0fc4c3e
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 17907847567
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ffc0cccfe3ff8cf30f08c0203083fc00000fc00c4c3e
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 17911095207
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff1c0c4c310fc73003c00c0000030000c00031
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc20f08f02030b0c20f373cdc0340cdc334c02
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c576tll c576tlr
noncomputable def c576trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033cccc3fecff8ffe03fb0fe3f08c3e3cf8cfe
noncomputable def c576trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03f33cf3f33fcc33f
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trl.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576trr.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 17911175207
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc4f3100c70310cc43c0cf030c000000c03300fc0
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c2cff4c023c080fdc3f433dcfc4ff1ccf43fd
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffb03333f83fecff8f3e03f8fc20f0b3c230fb0fe
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0ff3f3c3cccf33fcc33f
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 17987847327
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce300c03100030000030c31
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 17991095207
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03080ce300cc31000300000c400d
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 17991183207
noncomputable def c580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f103c4cf1f3c4c31000300000c7c31
noncomputable def c580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3083fdcff40fdffc403dc0f70fd
noncomputable def c580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c580tll c580tlr
noncomputable def c580trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00ffce300c3ce0338ccef338fce
noncomputable def c580trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30ffc3f03ffcff
noncomputable def c580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c580trl c580trr
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c580t⟩
theorem c580tll_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tll.values = true := by
  decide +kernel
theorem c580tlr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tlr.values = true := by
  decide +kernel
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c580tll c580tlr (by decide +kernel) c580tll_closed c580tlr_closed
theorem c580trl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trl.values = true := by
  decide +kernel
theorem c580trr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trr.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c580trl c580trr (by decide +kernel) c580trl_closed c580trr_closed
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 18003847207
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4ccc0000c4303100c00c30000000c00033000c0c0
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0f00c3303000fc0cce0ccc400c2003383003
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 18007047227
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331ccc7031cc3003130c40c0c3003000003000cc0300c
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f330c03fc0ff0ce300ccc2030b0c20338f03
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 18007047247
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x114c08000679530234ec2cf2ae6ce98002ca101a6000b2c753b0b3cab99da0000162753b000286400000008a04d36000010000000000401d34000010034ec000a1900000b3ca99
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a60166dce7a98059b7334f42cf275e76700009af000c2cf275f53d0b3c9d701a6000182e7a9e795d5ab3a6000100e7670059e4ed4ec002dd080030059e4e01a79e575680030002997
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 909190936386) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x167801640010000), (unpackWindows 10 3 5 0x353d1a7ad4ec69da7a9d9d301a73b380030000), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 909190936386) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 18007047267
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc4331ccc7031cc3003130c700cc30000ccc00000c000300030030c
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfccc33c0c0c300fcc03c3380033308302030b0c20338303
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071
