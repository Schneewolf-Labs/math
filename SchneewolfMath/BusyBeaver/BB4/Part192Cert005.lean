import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c488M : Machine 4 := unpackMachine4 23812647497
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c23c0c400f10cfc400fc000c0003c300f003fc
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ffcc0cc0f330c0fc0fce0c33b30ce00f383033
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 772655597
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3337cf103c4cf13fc70fc0ff303c00c303003f33fc
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff333cfcf30fccfceff383c23f37fcd0f38333
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 772663597
noncomputable def c490tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31c00c703fc30ff3c3fc303f3c0fc000c000fcc03f003fc
noncomputable def c490tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003733f13cfc7f3f13c3c7f0f1c03c430f1cc3c433f1
noncomputable def c490tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c490tlll c490tllr
noncomputable def c490tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cdfcf37f0cd0cf3733cd0c33730cdf0034c0cdf0334f0cd
noncomputable def c490tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3bc3c200f3b03ce00f0b03c2c0308c0c2f0308c3c2
noncomputable def c490tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c490tlrl c490tlrr
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c490tll c490tlr
noncomputable def c490trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fce3ff38cfcef3f383fcefcf380fce0cf3b33ce3cf3b0fce
noncomputable def c490trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cccf333fcccc0f33f0ccc333300ccf033330ccf3333
noncomputable def c490trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c490trll c490trlr
noncomputable def c490trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcf03f330fcfc3f33fccfff33f3ccc3f33cfccc03f3
noncomputable def c490trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33cfcff3f303fcfcff3
noncomputable def c490trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c490trrl c490trrr
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246734) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c490t⟩
theorem c490tlll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlll.values = true := by
  decide +kernel
theorem c490tllr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tllr.values = true := by
  decide +kernel
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c490tlll c490tllr (by decide +kernel) c490tlll_closed c490tllr_closed
theorem c490tlrl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlrl.values = true := by
  decide +kernel
theorem c490tlrr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlrr.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c490tlrl c490tlrr (by decide +kernel) c490tlrl_closed c490tlrr_closed
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trll.values = true := by
  decide +kernel
theorem c490trlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trlr.values = true := by
  decide +kernel
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c490trll c490trlr (by decide +kernel) c490trll_closed c490trlr_closed
theorem c490trrl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trrl.values = true := by
  decide +kernel
theorem c490trrr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trrr.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c490trrl c490trrr (by decide +kernel) c490trrl_closed c490trrr_closed
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246734) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 772671597
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf08c002f000bf00dcc034f00d0cf3400f13c0c7f031f00f00030c00f0c03c00ff033f1
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf0f3fc3cc30f303cccc0f3cc3ccf0330c0cf3033fc33830cecc338f0ce03f3bf033
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 775855457
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc400f10c3c400fc000c0c030000f03031
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc03ce03f3803c20c03400cd00f3400ce
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 775855597
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f13c3c700f1c03f000f10c3c7003c300f3c030000c0c030000f000fc
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3703cd3033430cdcc334f00d00334300dccfc4f3f1cc03700cd
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c493tll c493tlr
noncomputable def c493trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcecff3b0fceccf380fce33f3b03ce30f38c3c200f0b03c200f3833ce
noncomputable def c493trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fccc3f30c3cf30f300fcc00f3c03cc3f33c3ccccf33cfcccc0f3
noncomputable def c493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c493trl c493trr
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493trl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493trl.values = true := by
  decide +kernel
theorem c493trr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493trr.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c493trl c493trr (by decide +kernel) c493trl_closed c493trr_closed
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 8455879217
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf003c3ce0ccc30f0f34ff103340f100c033033c43c2
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 21255879217
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f383cd0f083333fc4cf10fc43f000c00f003c40cd
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 775935277
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd30008c03d3c3c433f1303f700313c0c7300c000c330300c33000f1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccccc0f330c0cf30330cccc33ceccf3830ce00f08c00ecc3380fce
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 8455951217
noncomputable def c497tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703100c303030c3331
noncomputable def c497tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff733d3fc7ff1c0f40fd
noncomputable def c497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c497tll c497tlr
noncomputable def c497trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ce3038f0e333b3c23c08cc20f08fc2
noncomputable def c497trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f00f0c3cf333f38333cccc00f
noncomputable def c497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c497trl c497trr
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c497t⟩
theorem c497tll_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tll.values = true := by
  decide +kernel
theorem c497tlr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tlr.values = true := by
  decide +kernel
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c497tll c497tlr (by decide +kernel) c497tll_closed c497tlr_closed
theorem c497trl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497trl.values = true := by
  decide +kernel
theorem c497trr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497trr.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c497trl c497trr (by decide +kernel) c497trl_closed c497trr_closed
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 21255951217
noncomputable def c498tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1ccc40f1c3c4cf000c00f0c3c3031
noncomputable def c498tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdccf40fdc3f7ff10fc73f13fc703d
noncomputable def c498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c498tll c498tlr
noncomputable def c498trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce3f08c0e3c383c23008f02330b3c2
noncomputable def c498trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff333cf38fce0cccf33
noncomputable def c498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c498trl c498trr
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c498t⟩
theorem c498tll_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tll.values = true := by
  decide +kernel
theorem c498tlr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tlr.values = true := by
  decide +kernel
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c498tll c498tlr (by decide +kernel) c498tll_closed c498tlr_closed
theorem c498trl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498trl.values = true := by
  decide +kernel
theorem c498trr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498trr.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c498trl c498trr (by decide +kernel) c498trl_closed c498trr_closed
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 2062247277
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x203c4cf13fc43cc00c000c0330c31
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03300380ce0f38333
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 2062247297
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c03303383ce0cccff103c4cf10f3003000300cc30c43c2
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 2062247477
noncomputable def c501tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f10ff0c3103c403c00c00f00fc00fc
noncomputable def c501tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc230083c2cf08ff1f3c43f1cfc7ff1
noncomputable def c501tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c501tll c501tlr
noncomputable def c501trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333f3b0330ccc3ce033b0ce333b3ce
noncomputable def c501trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f003f00f0c3c0cf
noncomputable def c501tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c501trl c501trr
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c501t⟩
theorem c501tll_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tll.values = true := by
  decide +kernel
theorem c501tlr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tlr.values = true := by
  decide +kernel
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c501tll c501tlr (by decide +kernel) c501tll_closed c501tlr_closed
theorem c501trl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501trl.values = true := by
  decide +kernel
theorem c501trr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501trr.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c501trl c501trr (by decide +kernel) c501trl_closed c501trr_closed
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 2062247497
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc003c00c303003c303c
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2cfc4ff1ffc7cf103c70f133c43f1
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c502tll c502tlr
noncomputable def c502trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccf3ce3f08cce0f38fce
noncomputable def c502trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf303c30fcc3f0cf
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trl.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502trr.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 4622247217
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf00cc0ce0f383330f08ff100080f100c0c3133c400e
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 5902247217
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3330f38033003cff10f080f100c0c3133c40ce
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 14862247337
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0ccc0ff0f08cf13fc43ce3f30f0c3330c0c00c000c0c300f1
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 14862247537
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc33303fc3c20fc4ff10f380f10ff0ffc03f00300fc0c3c33f0cf1
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 14862247597
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0f083ce0ccc0f133c4cfc00c0c3c3ff0ff1
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 17422247217
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc338c0e033b3c233083c23f0bff1f3c4ff1c3c403030c40f133c4c02
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff03f0cfc0ff3ccc333ccccfce0f3b3cec0cc03f
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 18702247217
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ce00f0830cecc33800f1000c0f031fc0c433f1
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00fcf03f0c3fc0f3303f3b3033fc0ccc03f
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 2) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 2) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 804647237
noncomputable def c510tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf33c0cc000c3000c3033033cc
noncomputable def c510tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0803c2c0f08f3f1c03c433f1ccfc7f3f1
noncomputable def c510tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c510tll c510tlr
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffccf3f333fccfcf33c3ccccf330fccffffecfff8fffef3ff80ffec3ff8cffe0fff80f33
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c510t⟩
theorem c510tll_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tll.values = true := by
  decide +kernel
theorem c510tlr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tlr.values = true := by
  decide +kernel
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c510tll c510tlr (by decide +kernel) c510tll_closed c510tlr_closed
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 2) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 804663257
noncomputable def c511tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c430f1cc3c400f1000c70031c03c4f3cc0cf3333cc3c33000300c33330ccfc333f3cc
noncomputable def c511tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f0803c2c0f08c0c20030b00c2f0308c0cd30037c00dfcfc433f1ccfc4f3f1c0037c0cd
noncomputable def c511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c511tll c511tlr
noncomputable def c511trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffb3ffe3fffbcffec3ff8cffe0fffbf3feccff8f3fef0ff803fec0ff8c3fe0cff80ffe
noncomputable def c511trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff33cfcccff33f3ccf0f3333ccc3f33fcccf33333cccfc333c0cccc3330cccc0f33
noncomputable def c511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c511trl c511trr
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c511t⟩
theorem c511tll_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tll.values = true := by
  decide +kernel
theorem c511tlr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tlr.values = true := by
  decide +kernel
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c511tll c511tlr (by decide +kernel) c511tll_closed c511tlr_closed
theorem c511trl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trl.values = true := by
  decide +kernel
theorem c511trr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511trr.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c511trl c511trr (by decide +kernel) c511trl_closed c511trr_closed
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 804671257
noncomputable def c512tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f1fcf3000f1c03c733cc000c030300cf30f3cc
noncomputable def c512tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3c2f033403c2c0f0b00cd3cfc7f3f100334c0cd
noncomputable def c512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c512tll c512tlr
noncomputable def c512trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffef3ff83ffecfffb0ffe000fb003e03ff8cffe
noncomputable def c512trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffccf3f333fccfcf3303ccf0f3333ccc3f33
noncomputable def c512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c512trl c512trr
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c512t⟩
theorem c512tll_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tll.values = true := by
  decide +kernel
theorem c512tlr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tlr.values = true := by
  decide +kernel
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c512tll c512tlr (by decide +kernel) c512tll_closed c512tlr_closed
theorem c512trl_closed : every (GhostNGram.checkLocal c512M c512S 2) c512trl.values = true := by
  decide +kernel
theorem c512trr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512trr.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 2) c512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c512trl c512trr (by decide +kernel) c512trl_closed c512trr_closed
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 2) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 804695257
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4fcc03c4f3000c0c300cc0ccc
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c20ffb0cdc03730d03373cd
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 804751257
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f433f1303f433cc000c0f030fc0c000f1
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccff03e03ffb303e3c3f7f0fd00f08f03e
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 804775257
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4fcc03c4ff000c0cf00fc0ccc
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c20ff83fd3fc703dc3f73fd
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 804783257
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff8333c3f73fd0f08cf13fc4fcc00c0ccc03c703d
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 804647277
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc002f000bf031003c433f1fc03033cc000c3300c3c030f031
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03303ccc3033cc0ccf0333c3fbf0fe303f830fecc3f80ffe
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 2) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 2) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 2084647297
noncomputable def c518tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fcc0330cccf3333f000330f000c00f00fc0c0c
noncomputable def c518tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf0b3f13fc7ff133c7cf130c40f1c3c43f1
noncomputable def c518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c518tll c518tlr
noncomputable def c518trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333cccfffe00cf0330ffb3feff080fec3f8ffe
noncomputable def c518trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3ff0f033f0cf0c3f30ffccc00fc03cf0f
noncomputable def c518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c518trl c518trr
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518tll_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tll.values = true := by
  decide +kernel
theorem c518tlr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tlr.values = true := by
  decide +kernel
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c518tll c518tlr (by decide +kernel) c518tll_closed c518tlr_closed
theorem c518trl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518trl.values = true := by
  decide +kernel
theorem c518trr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518trr.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c518trl c518trr (by decide +kernel) c518trl_closed c518trr_closed
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 5924647297
noncomputable def c519tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1c03c7f3cc0c0c730310cf3333cc000c0300ccc030f3cc
noncomputable def c519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fbc3c2003fb00fe00f0b03c2ccfc4f3f1fcfc4c3c2
noncomputable def c519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c519tll c519tlr
noncomputable def c519trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ccfffeffff80033f3ff83ffe03ffb0ffe33ffb3ffe
noncomputable def c519trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033fff33c003cc0cf0fccf3f33c3ccccf33f3cccff33
noncomputable def c519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c519trl c519trr
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c519t⟩
theorem c519tll_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tll.values = true := by
  decide +kernel
theorem c519tlr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tlr.values = true := by
  decide +kernel
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c519tll c519tlr (by decide +kernel) c519tll_closed c519tlr_closed
theorem c519trl_closed : every (GhostNGram.checkLocal c519M c519S 2) c519trl.values = true := by
  decide +kernel
theorem c519trr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519trr.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 2) c519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c519trl c519trr (by decide +kernel) c519trl_closed c519trr_closed
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 12324647297
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fef03f833f1003c4f0f100f0833cccc0c7f00c000c3300c3c333f031
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00f3033f3333fc0cc333303cccc033f00cf33fefc3f833fe03ff8f033
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 2) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 14884647297
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccc0ff303f80ffe300cc00f10cfc433cc000c3300ccc0c403c2
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 18724647297
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f800f10cfc403c20cf333031000c3300cfc033f031
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff3c0cc0f33cc0fcc0333c3fbf0fe03ffbc033
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 2) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 2) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 22564647297
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0ff8333c0fccf13fc4fcc00c0ccc03c43c2
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 23844647297
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308ff103080f100c0ccc3f30cf1
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff03f3f083fe0ccc33f
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 804663437
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc70031003c7f0f13c3f3f0fc000c3f030fc0f033fc
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc0ffe3cccff33300f08f3fe3c337f0cdf030bf3fe
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 2) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 2) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 804695437
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fe0ccffcd0f34fcd0f08ff133340f13ff3ffc33c7ccd
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 804703437
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4cf1fff3cfc3ff0031fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff83330308fcdff343c23334f0dfc37c0d0034c0d0c37ccd
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 804711437
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0ff0ffc0cf000c3c30fcc3cf0
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc7ffc30c7cfc3cf3f3c33f0ffc
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c528tll c528tlr
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3fe00cff3e0cf8f3e03f83023f37fcdf334cf13fc4ccd0f343c2
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 804775437
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3c20ff8cfd33c4ff1f3f7ffc0ff0ffc33f0030f0c3c3cf3f00f1
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 804783437
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fff43c20ff83fd3fc4cfdf3f4ffd
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 804791437
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc00c3c30f0f3cfc
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefff83c23fc4cfdf3f43fe
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 804655457
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c730313c0c7f0313c0f3f03c000c3c03ccc0f033fc
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf333c3fbf0fe03ff830fe3c33403c2f03fb30fe
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 804703457
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d33c4ff1003403100c0cfc3ff00f1
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c20ffbfcd3c37f0df3340c2
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 804711457
noncomputable def c534tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3ff030f3c3c33c3cf000c3c30fcc0ff0
noncomputable def c534tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7f3103c4cf130c7c31f3f0ffcfff0f31
noncomputable def c534tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c534tll c534tlr
noncomputable def c534trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbfcd0c083c2f3343cdf037f0d3334fcd
noncomputable def c534trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccffefff803333fbcfe3cfbf3e03f83fe
noncomputable def c534tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c534trl c534trr
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c534t⟩
theorem c534tll_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tll.values = true := by
  decide +kernel
theorem c534tlr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tlr.values = true := by
  decide +kernel
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c534tll c534tlr (by decide +kernel) c534tll_closed c534tlr_closed
theorem c534trl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trl.values = true := by
  decide +kernel
theorem c534trr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534trr.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c534trl c534trr (by decide +kernel) c534trl_closed c534trr_closed
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 804751457
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffe03ccff0fd00f0bf03e003c433f1000c3f0300cff0f0fd
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 804783457
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3c20ff8ffdf3f43fdfff7c3d0fc4ff103c403033f0ffc33c4cfd
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 3364647477
noncomputable def c537tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x24314f195d400f75a4d48000f19aed9ddae7000000c501b620003c64044f76b9caed3ddae72bb400173c0000000c01734000b0c0110c55cf0046776b9c
noncomputable def c537tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x115c00cd1600014f449ad5c0006020099dd9e84d2c0006020000c5180918a776781b629dd9e05188f7678101876775e6b91d9dd79b623dd9e04024f767a1
noncomputable def c537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187099766137) c537tll c537tlr
noncomputable def c537trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2dacf7609246b9dd824abb5d9de8aaed00f7a28045d9de8a46b3dd824adac03ed7646b767b5d80027768625cd00f692915cf7605246b00fb5dadadd9ed76
noncomputable def c537trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x11ae77a4b7b6b9de92dd1acf7a4b70117608abebb5d822afb6b3de92dc002779847aed006897d73401922f000146240c001da09034573da50dc045d8225f
noncomputable def c537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 196200587410) c537trl c537trr
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 31052070) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 2 6 0x7679dd3dd00f0c5003000), (unpackWindows 7 2 6 0xaedb6b46b4570115cd000), c537t⟩
theorem c537tll_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tll.values = true := by
  decide +kernel
theorem c537tlr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tlr.values = true := by
  decide +kernel
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187099766137) c537tll c537tlr (by decide +kernel) c537tll_closed c537tlr_closed
theorem c537trl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537trl.values = true := by
  decide +kernel
theorem c537trr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537trr.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 196200587410) c537trl c537trr (by decide +kernel) c537trl_closed c537trr_closed
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 31052070) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 4644647477
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00833f1f000bf031000c3f03c0cff000f1
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c0f333c03cf0333c3fbf0fe03ffbf033
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 2) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 5924647477
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0833f13c00bf0020cff33031000c3303cfc0f000f1
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03c300fcc03cf00f300cfc033f03f8f0fe03ff80f33
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 8484647477
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30020cff000f10cfc4f03c000c0003c0c0f3f03c
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f0003c300f3c03c0ffefc00803c23c3f80f33
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 12324647477
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f002003c433f13c00833fc000c0303cfc0f03031
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f0003c300f3c03c0033003f8f0fe03ff80f33
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 16164647477
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fff03f03ff8f0fefc3f80f33fc00800f10cfc433fc000c3f03cfc0c403c2
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 17444647477
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03f3c3f80ffe03ccc33f1fc00833fc000c3f03c003c403c2
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 2) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 18724647477
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f03cccf03f03ff8f0fefc3fbf033fc00800f10cfc433fc000c3f03cfc0c403c2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 23844647477
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03f03cccf03ffc3f830fe3c3f80ffefc00800f10cfc7f03c000c0f03c0cff003c2
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 2084647497
noncomputable def c546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f33fcf0f30fc33f03f0cfc00f000c3030c3c303c
noncomputable def c546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff10f083f1cfc4ff1c3c4cf1fff3c3103c7cf1
noncomputable def c546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c546tll c546tlr
noncomputable def c546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf333fff8c33f0cc3fecff8cfe3f0bfc2f3f8ffe
noncomputable def c546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0c3f30ffcccc0ff03cf0f
noncomputable def c546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c546trl c546trr
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c546t⟩
theorem c546tll_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tll.values = true := by
  decide +kernel
theorem c546tlr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tlr.values = true := by
  decide +kernel
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c546tll c546tlr (by decide +kernel) c546tll_closed c546tlr_closed
theorem c546trl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trl.values = true := by
  decide +kernel
theorem c546trr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trr.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c546trl c546trr (by decide +kernel) c546trl_closed c546trr_closed
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 5924647497
noncomputable def c547tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1fcff03031fc0c433fc000c0303cfc0f333fc
noncomputable def c547tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03fbc3c2003f803c20cfc733f1fcfc703c2
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c547tll c547tlr
noncomputable def c547trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cffffec00cfcffefc3f80ffec3ff8fffe
noncomputable def c547trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33fc00f3c33cff3303ccf0f33f3ccfff33
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c547t⟩
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tll.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlr.values = true := by
  decide +kernel
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trl.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trr.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 12324647497
noncomputable def c548tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbbf600032a6efd8003cc10000000ca06efbb28c7e4bbd20000a040048065999002e3831f92efb80037e4bbee0531f9000b80657cc00000000602efb8000794bbee0001f9000bb28c7e4
noncomputable def c548tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1778079bee7dde01e6fb81778019bee00010666e980005199ba67dde0066fb81778005ba67dde0016e9aefdb28ccd100123833344004b28ccd100000194c080000cb3ba6
noncomputable def c548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3229145681105) c548tll c548tlr
noncomputable def c548trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x177a994db37ddea6536cdf77800adb37dde000143c177800381705de01c36cc0000ca64830001065120df77d199bee7ddea666fb8177d199bee7dde000120c0005194483
noncomputable def c548trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x177b28ca5f7ddeca3297c0000e0ca5f05de053297df77814ca5f0000ca3297eefba99463f002f46518fc00b807063f7ddf46536ceefb800a63f002ea6518feefbd19463f
noncomputable def c548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100883058099) c548trl c548trr
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100841135086) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x28ca299400e0ca30706014c001401940018000), (unpackWindows 5 3 5 0x5df7002efbbc1778000), c548t⟩
theorem c548tll_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tll.values = true := by
  decide +kernel
theorem c548tlr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tlr.values = true := by
  decide +kernel
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3229145681105) c548tll c548tlr (by decide +kernel) c548tll_closed c548tlr_closed
theorem c548trl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trl.values = true := by
  decide +kernel
theorem c548trr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548trr.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100883058099) c548trl c548trr (by decide +kernel) c548trl_closed c548trr_closed
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100841135086) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 14884647497
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf333c3fc0ffe3c3fbf0fefc0cc00f10cfc433fc000c3f03cfc0c403c2
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 18724647497
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c4ffc00c3c3c33f3c31
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3ffc3333fbcfe0ff8333
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 21284647497
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff0ff8333f0fccf13fc4ffc00c0cfc03c43c2
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 23844647497
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7c3103c4cf1f3f0ffc00c3c3c33f3ffc
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc333f0ffcff3ffbffe33fbcfe0ffbc33
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 5924647597
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c03303f83fe0cccff103c4cf13ff003030f0cfc30c43c2
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 18724647597
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f8cf13fc43c23ff3c3100c3c3c33f00f1
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0ffbc330ccccff
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 807855237
noncomputable def c555tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfc700f10cfc7c0cc000c3000c3033000f1
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0803c2c0f08f3cdfcfc433cdccf37f3cd
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c555tll c555tlr
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffccf3f333fccfcf33c3ccccf330fccffffecfff8fffef3ff80ffec3ff8cffe0fff80f33
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c555t⟩
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 807855257
noncomputable def c556tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc433f1ccfc400f1000c0c0ccf033300f1
noncomputable def c556tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f0803c2c0f08f3cdc003433cdccf37f3cd
noncomputable def c556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c556tll c556tlr
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffccf3f333fccfcf33c3ccccf330fccffffecfff8fffef3ff80ffec3ff8cffe0fff80f33
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c556t⟩
theorem c556tll_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tll.values = true := by
  decide +kernel
theorem c556tlr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tlr.values = true := by
  decide +kernel
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c556tll c556tlr (by decide +kernel) c556tll_closed c556tlr_closed
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 807855277
noncomputable def c557tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f1ccfc430f1003c700f1cc3c7c0cc0c0c4c00c000c0c030303333031
noncomputable def c557tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c230f0b00023cf37f3cd00f0b30cd0cf37300dfcfc4300d0c33733cd
noncomputable def c557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c557tll c557tlr
noncomputable def c557trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffef3ff80ffe30ffbc3fec3ffbc0fe00ffb00fec00f800fe303fb03fe
noncomputable def c557trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33ffccc3f3333ccfcf33cfccfc03303ccffffecfff8fffe300cf0f33
noncomputable def c557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c557trl c557trr
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c557t⟩
theorem c557tll_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tll.values = true := by
  decide +kernel
theorem c557tlr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tlr.values = true := by
  decide +kernel
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c557tll c557tlr (by decide +kernel) c557tll_closed c557tlr_closed
theorem c557trl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557trl.values = true := by
  decide +kernel
theorem c557trr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557trr.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c557trl c557trr (by decide +kernel) c557trl_closed c557trr_closed
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 807855337
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc0c3330cc33000c00c0c303cc300c
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c20ff8ccd33c4ff10334fcd
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 807855357
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc313cc730cc3333ccc3c33f000c3030ccc300c
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3c203f83fe3c34ccd33c4ff13034fcd
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 807855397
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d3334ff133c7cf1ffc73ccf0c700c00c3030c3300f1
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf33fccfc33fff8c330ccfcfe0ff83c23f37fcd33f8ffe
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 807855437
noncomputable def c561tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0fc003c4c03ccc0f0c0fc3c0c0003c000c03030cc0c3003c
noncomputable def c561tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd0cf34c0cdf033430cdfcfc400cd0cfc733f13cfc700cd
noncomputable def c561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c561tll c561tlr
noncomputable def c561trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cffe0fff80ffec3ff8cffec0f08c3c23cf37f3cd00f0bc3c2
noncomputable def c561trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc3f33cfcccff33c3ccccf333fffbfffe03ccfcf33
noncomputable def c561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212990) c561trl c561trr
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c561t⟩
theorem c561tll_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tll.values = true := by
  decide +kernel
theorem c561tlr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tlr.values = true := by
  decide +kernel
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c561tll c561tlr (by decide +kernel) c561tll_closed c561tlr_closed
theorem c561trl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561trl.values = true := by
  decide +kernel
theorem c561trr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561trr.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212990) c561trl c561trr (by decide +kernel) c561trl_closed c561trr_closed
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 807855457
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f1003c430f1cc3c4c0fc000c0c030300f33031
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300ff8c3fe03ff803c20c33730cd0cf34c0fe
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 807855537
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c0cf00fc303c
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333f343c20ff8ccd33c43f13fc43cd
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 807855557
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83333334fcd0f080f133c70fc00c303ccff0ff1
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 807855597
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3334cf1f3c4ff1c3f33fc00c3030c0f00f1
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcc33333cfcf30ff8ffe3f37fcd0f0bffe
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 807863217
noncomputable def c566tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0037000d30034f3f10cfc733f1fcfc4f0f10c3c730f1003c40030000c70031c03c7f0f1
noncomputable def c566tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f0803c2c0f08c0c20030b00c2f0308f3cd0cf3733cd3c337c0cd0c33730cdfc337f3cd
noncomputable def c566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c566tll c566tlr
noncomputable def c566trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffb3ffe3fffbcffec3ff8cffe0fffbf3feccff8f3fef0ff803fec0ff8c3fe0cff80ffe
noncomputable def c566trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff33cfcccff33f3ccf0f3333ccc3f33fcccf33333cccfc333c0cccc3330cccc0f33
noncomputable def c566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c566trl c566trr
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c566t⟩
theorem c566tll_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tll.values = true := by
  decide +kernel
theorem c566tlr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tlr.values = true := by
  decide +kernel
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c566tll c566tlr (by decide +kernel) c566tll_closed c566tlr_closed
theorem c566trl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566trl.values = true := by
  decide +kernel
theorem c566trr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566trr.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c566trl c566trr (by decide +kernel) c566trl_closed c566trr_closed
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 8487879217
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd3fc40cd33340f100c0c303cc0cf1
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f30fc33f00f0ff8333003c30f
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 1) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 21287879217
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd33c43f13fc4ff000c0cf00fc00f1
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc3333f343c20ffb03f
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 1) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 807935337
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3c20ff8cfd33c4ff13ff7fccfc33cccf0300300030c0c3c300f1
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 807935537
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c03f0f0f3cfc
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c20ff8cfd33c43f13fc4ffd
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 807975437
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc3c20ffbcfd33c4ff133f4ffd
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 5931047217
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f803c2cc0fbf03e0cfc4f002000c33031003c7f002
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03c300fcc03cf00f300cfc0333c3f833fe03ff80f33
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 8491047237
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf008cf1f3c4ff13033c0c00c303000300f1
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffff8333303c3fef0f8cfef3f8ffe
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 8491047257
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc2fc080c23fc40f133c7c020cc4031c0c4c0c00c000cf033331
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f303fffe0ccfc0f0ff8cfef3fbc3e0f0bfc2fcf8ffe
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 8491047277
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020f0800233c4ff1c008c31f0c4c0c00c000cf0300f1
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3300ccc330ccc3fe3ff8cfef0f80fef3fbffe
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192
