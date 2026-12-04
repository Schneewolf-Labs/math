import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2853M : Machine 4 := unpackMachine4 14133471257
noncomputable def c2853tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1d321d2cb55a000002cb2d5601d320b2cb55a001d3755448540074dd74b215001d32d5448540074c02cb558001d301d2c8540074cb2cb215001d374b2c85400001536158700000000003004cf4c00000c0001d30000080c0074c02cb215001d32dd2c854
noncomputable def c2853tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xc5010001cb2cb55e074c8000005011d321d75d55a074c801d755681d320b75d55a074cf0002d5781d320b2dd55a074c8000755681d32002dd55a000162d5455681d320b74b55a074c875d2d56800059d55155a074c874b75568
noncomputable def c2853tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128402372875624) c2853tlll c2853tllr
noncomputable def c2853tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1d320b2dd68b474c800075a2d1d32002dd68b474c82dd2da2d1d321d2cb68b474c801d2da2d1d321d74b68b474c800b2da2d0074dd755348474c80002da2d0074c0755348400002cb5581d0074cb2d5348401d374b54d210074cb755348474c82cb2da2d
noncomputable def c2853tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x31470200058b54d6a14001675535a850001cb2d5793474c875d55a451d33c00037934000055154d591d3200755691474c82cb55a451d321d2d5691474c875d75a2d1d320075d68b474c82dd75a2d0074c02d560f474c82dd55a45
noncomputable def c2853tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128404300454445) c2853tlrl c2853tlrr
noncomputable def c2853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 750077185) c2853tll c2853tlr
noncomputable def c2853trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x4c868075d74b9321a2cb75d2e4c869d2dd74b9321a00075d2e4c868b74b74b9321a75d2dd2e4c86802dd74b9321a74b2dd2e4c86802cb74b9321a2cb2dd2e4c868000074b80000455347024cf7800002c3801d300014f224c868000b74b9321a01d2dd2e
noncomputable def c2853trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1de2cb2cb5600060b2cb2d59321a2cb2cb564c86802cb2d5874d80002cb560006002cb2d5801de00b2cb560001cb54d8538059a2dd5513601669d75544d8059a74b551364c869d75d74b8059a2cb5513601668075544d800077553614e
noncomputable def c2853trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 336562996337966) c2853trll c2853trlr
noncomputable def c2853trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x4c868b2cb75d9321a0002dd764c86802cb75d9321a75d74b564c868075d2d59321a2dd74b564c868000075d9321a2cb74b564c868001d2d59321a00b74b564c868b74b2d59321a74b2cb5600779d2cb2d59321a01d2cb564c869d74b2d59321a74b74b56
noncomputable def c2853trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x7551553370001cb2d54c5c000774b553171d33c00004c5d321a2dd75d764c869d75d75d800070000d3174c869d2dd75d9321a00b75d764c868b2dd75d9321a75d2dd764c868074b75d9321a2dd2dd764c868001d75d9321a01d75d76
noncomputable def c2853trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 336564185128310) c2853trrl c2853trrr
noncomputable def c2853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 105037089622) c2853trl c2853trr
noncomputable def c2853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 760301314) c2853tl c2853tr
noncomputable def c2853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 26 3 6 0x75d74b75d01d75d2dd2cb7402dd00075d7552dd54075555155d2d52cb55d5512d545d54d2d535d74b2dd2c074b74b2cb2cb00b2c000b0000c0000), (unpackWindows 6 3 6 0x5801d31d33c74c80001c0000), c2853t⟩
theorem c2853tlll_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tlll.values = true := by
  decide +kernel
theorem c2853tllr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tllr.values = true := by
  decide +kernel
theorem c2853tll_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128402372875624) c2853tlll c2853tllr (by decide +kernel) c2853tlll_closed c2853tllr_closed
theorem c2853tlrl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tlrl.values = true := by
  decide +kernel
theorem c2853tlrr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tlrr.values = true := by
  decide +kernel
theorem c2853tlr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128404300454445) c2853tlrl c2853tlrr (by decide +kernel) c2853tlrl_closed c2853tlrr_closed
theorem c2853tl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 750077185) c2853tll c2853tlr (by decide +kernel) c2853tll_closed c2853tlr_closed
theorem c2853trll_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853trll.values = true := by
  decide +kernel
theorem c2853trlr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853trlr.values = true := by
  decide +kernel
theorem c2853trl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 336562996337966) c2853trll c2853trlr (by decide +kernel) c2853trll_closed c2853trlr_closed
theorem c2853trrl_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853trrl.values = true := by
  decide +kernel
theorem c2853trrr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853trrr.values = true := by
  decide +kernel
theorem c2853trr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 336564185128310) c2853trrl c2853trrr (by decide +kernel) c2853trrl_closed c2853trrr_closed
theorem c2853tr_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 105037089622) c2853trl c2853trr (by decide +kernel) c2853trl_closed c2853trr_closed
theorem c2853t_closed : every (GhostNGram.checkLocal c2853M c2853S 2) c2853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 760301314) c2853tl c2853tr (by decide +kernel) c2853tl_closed c2853tr_closed
noncomputable def c2853 : VerifiedNonhalting4 := ⟨c2853M,
  GhostNGram.check_neverHalts c2853M c2853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2853t_closed)⟩
noncomputable def c2854M : Machine 4 := unpackMachine4 14136671257
noncomputable def c2854tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c500000a062d88173b648b633cced90078cf33b54000000006022d8800018001e200010322d88000b64
noncomputable def c2854tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6c6d99e66e5b1b2e799b93c6d99e66e5b1b00199b90000000ca0400066752813c6c00666e4f1b2e799b9
noncomputable def c2854tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1862673629825) c2854tlll c2854tllr
noncomputable def c2854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3c5ab9e67a5b16800b9e9000eb9e67a5b1b667974d6c6cb9e5d34f1b667974d3c5a002e7a5b1b000b74d3c5b99d7515b16e675d456c5ab9d7515b168003d45000eb9d7514f16ae75d45000f99d7514f1b2e7974d
noncomputable def c2854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036831964485) c2854tll c2854tlr
noncomputable def c2854trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e20015a8a2dd000058e00013ccea780000065382000f99e67a4f16e6799e96c5b99e67a40004ea5382
noncomputable def c2854trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b753ccf35a2dd0173cd601f53ccf35a2d8cf33ab601e205ceada2d88173ab601e33ccead807d0173cd6
noncomputable def c2854trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2432830540974) c2854trll c2854trlr
noncomputable def c2854trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6c5b99e633db16ae798cf3c5b99e633db1680198cf000f99d625cf1680198cf3c5ab9e633db1680008978d9d3ccf398f1680008978b633ccdb6807883336da8b620ccdb68078cf336da8d9c05cf3980038003897
noncomputable def c2854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394578507482) c2854trl c2854trr
noncomputable def c2854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861514402281) c2854tl c2854tr
noncomputable def c2854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x66795cf2006733acf3302e6002c0018000), (unpackWindows 8 3 5 0x6c6c78da2d880f16c5a78b40038000), c2854t⟩
theorem c2854tlll_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tlll.values = true := by
  decide +kernel
theorem c2854tllr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tllr.values = true := by
  decide +kernel
theorem c2854tll_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1862673629825) c2854tlll c2854tllr (by decide +kernel) c2854tlll_closed c2854tllr_closed
theorem c2854tlr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tlr.values = true := by
  decide +kernel
theorem c2854tl_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036831964485) c2854tll c2854tlr (by decide +kernel) c2854tll_closed c2854tlr_closed
theorem c2854trll_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854trll.values = true := by
  decide +kernel
theorem c2854trlr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854trlr.values = true := by
  decide +kernel
theorem c2854trl_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2432830540974) c2854trll c2854trlr (by decide +kernel) c2854trll_closed c2854trlr_closed
theorem c2854trr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854trr.values = true := by
  decide +kernel
theorem c2854tr_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394578507482) c2854trl c2854trr (by decide +kernel) c2854trl_closed c2854trr_closed
theorem c2854t_closed : every (GhostNGram.checkLocal c2854M c2854S 2) c2854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861514402281) c2854tl c2854tr (by decide +kernel) c2854tl_closed c2854tr_closed
noncomputable def c2854 : VerifiedNonhalting4 := ⟨c2854M,
  GhostNGram.check_neverHalts c2854M c2854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2854t_closed)⟩
noncomputable def c2855M : Machine 4 := unpackMachine4 14139871257
noncomputable def c2855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3f233cbcf2c0f80f13337c0c00c3c30c0c7ccd
noncomputable def c2855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2855t⟩
theorem c2855t_closed : every (GhostNGram.checkLocal c2855M c2855S 1) c2855t.values = true := by
  decide +kernel
noncomputable def c2855 : VerifiedNonhalting4 := ⟨c2855M,
  GhostNGram.check_neverHalts c2855M c2855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2855t_closed)⟩
noncomputable def c2856M : Machine 4 := unpackMachine4 14082279257
noncomputable def c2856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370f103370cdf03303100c0c30f0c00f1
noncomputable def c2856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ff03ff0fccff3fcbff2f3c83f2cfc803f
noncomputable def c2856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2856tl c2856tr
noncomputable def c2856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2856t⟩
theorem c2856tl_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tl.values = true := by
  decide +kernel
theorem c2856tr_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856tr.values = true := by
  decide +kernel
theorem c2856t_closed : every (GhostNGram.checkLocal c2856M c2856S 1) c2856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2856tl c2856tr (by decide +kernel) c2856tl_closed c2856tr_closed
noncomputable def c2856 : VerifiedNonhalting4 := ⟨c2856M,
  GhostNGram.check_neverHalts c2856M c2856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2856t_closed)⟩
noncomputable def c2857M : Machine 4 := unpackMachine4 14082295257
noncomputable def c2857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fc3303103c430c00c3c30f030f0c
noncomputable def c2857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffffcbc3f33fc3f2f334cf2f3c8ff2
noncomputable def c2857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2857tl c2857tr
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2857t⟩
theorem c2857tl_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tl.values = true := by
  decide +kernel
theorem c2857tr_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tr.values = true := by
  decide +kernel
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2857tl c2857tr (by decide +kernel) c2857tl_closed c2857tr_closed
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 14082303257
noncomputable def c2858tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4a1281d01da01ca0b400042502810000000ca040003e50281000127ca074076c9f27c001db2849f00076800040c00000000601ab6800018001da01c9f00ed40000281
noncomputable def c2858tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xef941a5c003c2506973b560001a5c0038003697000e3941a5c000006538200012814e08003c24f935000e393e4d4003be4f935000e39424d407680055a2
noncomputable def c2858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383658805) c2858tl c2858tr
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1284a4f9007284a0f940728424f7c9e393c0018000), (unpackWindows 4 3 5 0x1da76ac0038000), c2858t⟩
theorem c2858tl_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858tl.values = true := by
  decide +kernel
theorem c2858tr_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858tr.values = true := by
  decide +kernel
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 2) c2858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383658805) c2858tl c2858tr (by decide +kernel) c2858tl_closed c2858tr_closed
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 14088711257
noncomputable def c2859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c3c4ccdf33703100c3c30f0300f1
noncomputable def c2859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffc3bc3f33fc30e0fc8ff2ffc8f0e
noncomputable def c2859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2859tl c2859tr
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2859t⟩
theorem c2859tl_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859tl.values = true := by
  decide +kernel
theorem c2859tr_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859tr.values = true := by
  decide +kernel
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 1) c2859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2859tl c2859tr (by decide +kernel) c2859tl_closed c2859tr_closed
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 14091911257
noncomputable def c2860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f3340f2c3c80f1c3c7c0c00c3c30c0c4ccd
noncomputable def c2860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fff0e30ffc3f0c3b30ecfc8ff2ffc8f0e
noncomputable def c2860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2860tl c2860tr
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2860t⟩
theorem c2860tl_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tl.values = true := by
  decide +kernel
theorem c2860tr_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tr.values = true := by
  decide +kernel
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2860tl c2860tr (by decide +kernel) c2860tl_closed c2860tr_closed
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 14101511257
noncomputable def c2861tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2da37bdf80eb68def7e03ada01bdf80eb680037e002da01bdf81ab6806f7e0000e3c4acd0076bf1240c0000fc4a0700003f1218000000000601ab6800018001da0001030003bf12b34
noncomputable def c2861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1d6f7bf0d4ed5bdefc353b5637bf0d40058defc3501d637bf0d4005bdefc353b56000f0d400000032810001890ca05ab6bdef7e002daf7bdf80eb6bdef7e03b500000a04075806fc35
noncomputable def c2861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1835710478304) c2861tll c2861tlr
noncomputable def c2861trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf7e24b8003bdf892e01da01e24b807680055a201dafc556880038df892e00000194e080083df8ac901ecf7e2b2407b0df8ac93b5037e2b240080df8ac93b50f7e2b240004865382
noncomputable def c2861trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x75bdf86d73b56f7e1b5ced58df86d7001637e1b5c0758df86d70016f7e1b5c0038003697000f890da5c003bf155da0000fc557080038f155da3b560001a5c07580786d7
noncomputable def c2861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31874582830) c2861trl c2861trr
noncomputable def c2861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33018055369) c2861tl c2861tr
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1efc0df800f0fc49ef78def00df890c0018000), (unpackWindows 6 3 5 0x769dab01d6002c0038000), c2861t⟩
theorem c2861tll_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tll.values = true := by
  decide +kernel
theorem c2861tlr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tlr.values = true := by
  decide +kernel
theorem c2861tl_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1835710478304) c2861tll c2861tlr (by decide +kernel) c2861tll_closed c2861tlr_closed
theorem c2861trl_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861trl.values = true := by
  decide +kernel
theorem c2861trr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861trr.values = true := by
  decide +kernel
theorem c2861tr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31874582830) c2861trl c2861trr (by decide +kernel) c2861trl_closed c2861trr_closed
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33018055369) c2861tl c2861tr (by decide +kernel) c2861tl_closed c2861tr_closed
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 14104711257
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38e4e935000e39464d4000464e2810000000ca040003a4e2813b56000e4d4076c9d28b801db28ca2e0076800040c00000000601ab6800018001da01ca2e0ed40000281
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xee939a5c003c64e6973b560001a5c0038003697000e3939a5c0004a3271e01da001568800049c5382000f19464d4000006538200012749c78076807272e
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1000675637) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x128ca4e900728ca2e944728c64e749c39380018000), (unpackWindows 4 3 5 0x1da76ac0038000), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 2) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 2) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 2) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1000675637) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 14120711257
noncomputable def c2863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbcf13337ccdc0c40f100c3c30f030cf1
noncomputable def c2863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff3ffbffef0fff3e0fc833e3cf83fe
noncomputable def c2863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2863tl c2863tr
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2863t⟩
theorem c2863tl_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863tl.values = true := by
  decide +kernel
theorem c2863tr_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863tr.values = true := by
  decide +kernel
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2863tl c2863tr (by decide +kernel) c2863tl_closed c2863tr_closed
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 14123911257
noncomputable def c2864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfffcfbc3f0cfbcf20fc8f3ef3340f13337c0c00c3c30c0c4cf2
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2864t⟩
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  decide +kernel
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 14136711257
noncomputable def c2865tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400046912816adb48d2510ed400002815b500000a0407680749446ada01d2510076800040c00000000601ab680001806ada0001030076d234944
noncomputable def c2865tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b643a45f44ed946917d13b64000df456d900037d13b643a45f44003c691a353b571a468d4ed58e91a355b56000e8d40038e91a355b563a468d56d5c691a35
noncomputable def c2865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019383659061) c2865tll c2865tlr
noncomputable def c2865trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6ada01bd728076d22f5ca01db48d22b9ab6d2348ae01da01bd729ab680055a201da01d22b8000523489e00000194e08000522538201da0015689ab680748ae
noncomputable def c2865trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xed5c6916bf5b571a45afd6d580036bf3b563a45afd6d58e916bf000e3a45a5c003c6916973b560001a5d6d58000697000e000da5ced580036bf
noncomputable def c2865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1835782043082) c2865trl c2865trr
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1570152978385) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x291a00748d223a440018000), (unpackWindows 6 3 5 0x1ab680ed5b5676ac0038000), c2865t⟩
theorem c2865tll_closed : every (GhostNGram.checkLocal c2865M c2865S 2) c2865tll.values = true := by
  decide +kernel
theorem c2865tlr_closed : every (GhostNGram.checkLocal c2865M c2865S 2) c2865tlr.values = true := by
  decide +kernel
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 2) c2865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019383659061) c2865tll c2865tlr (by decide +kernel) c2865tll_closed c2865tlr_closed
theorem c2865trl_closed : every (GhostNGram.checkLocal c2865M c2865S 2) c2865trl.values = true := by
  decide +kernel
theorem c2865trr_closed : every (GhostNGram.checkLocal c2865M c2865S 2) c2865trr.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 2) c2865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1835782043082) c2865trl c2865trr (by decide +kernel) c2865trl_closed c2865trr_closed
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 2) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1570152978385) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 14143111257
noncomputable def c2866tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f2fc334f0f2f03c400f1303c4f0cdfcc30330c3cc30f00c000c3f030fc033c031
noncomputable def c2866tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3fffcff033fcf0fffc3fc3cfffc0fcf33efccfbf3f20cfc8f3f20ccf830ff
noncomputable def c2866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2866tl c2866tr
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2866t⟩
theorem c2866tl_closed : every (GhostNGram.checkLocal c2866M c2866S 2) c2866tl.values = true := by
  decide +kernel
theorem c2866tr_closed : every (GhostNGram.checkLocal c2866M c2866S 2) c2866tr.values = true := by
  decide +kernel
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 2) c2866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2866tl c2866tr (by decide +kernel) c2866tl_closed c2866tr_closed
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 14274319257
noncomputable def c2867tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303103c7c0cf333fccf3c0ff000c3c3033c3ff0
noncomputable def c2867tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8fcdff37032f3343cdc0370cd33373cd
noncomputable def c2867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2867tll c2867tlr
noncomputable def c2867trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0cc03f00c303cfc8ff233cbcf20fcbff2
noncomputable def c2867trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffccfcf3f30ffc3f0cfff3f
noncomputable def c2867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c2867trl c2867trr
noncomputable def c2867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2867tl c2867tr
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2867t⟩
theorem c2867tll_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tll.values = true := by
  decide +kernel
theorem c2867tlr_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tlr.values = true := by
  decide +kernel
theorem c2867tl_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2867tll c2867tlr (by decide +kernel) c2867tll_closed c2867tlr_closed
theorem c2867trl_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867trl.values = true := by
  decide +kernel
theorem c2867trr_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867trr.values = true := by
  decide +kernel
theorem c2867tr_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c2867trl c2867trr (by decide +kernel) c2867trl_closed c2867trr_closed
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2867tl c2867tr (by decide +kernel) c2867tl_closed c2867tr_closed
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 14466319257
noncomputable def c2868tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33ccc0030c0cf033cf03fc3f3000c3c3033c3ff0
noncomputable def c2868tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd33373f1c03730dccc40f100c70310cc70f1
noncomputable def c2868tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2868tll c2868tlr
noncomputable def c2868trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc030fc8ff2ffc80f233c8fcd0f373cdff37cf2
noncomputable def c2868trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff0fc33f3c0ff0330fcf3f
noncomputable def c2868tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2868trl c2868trr
noncomputable def c2868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2868tl c2868tr
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2868t⟩
theorem c2868tll_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tll.values = true := by
  decide +kernel
theorem c2868tlr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tlr.values = true := by
  decide +kernel
theorem c2868tl_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2868tll c2868tlr (by decide +kernel) c2868tll_closed c2868tlr_closed
theorem c2868trl_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868trl.values = true := by
  decide +kernel
theorem c2868trr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868trr.values = true := by
  decide +kernel
theorem c2868tr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2868trl c2868trr (by decide +kernel) c2868trl_closed c2868trr_closed
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2868tl c2868tr (by decide +kernel) c2868tl_closed c2868tr_closed
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 14530319257
noncomputable def c2869tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cccff33c0c3fc3ff0fc33f3033c3c3000c0c303cc3cf0
noncomputable def c2869tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd333730d3037c0d03373f100340f1c0c7331c3c700d
noncomputable def c2869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2869tll c2869tlr
noncomputable def c2869trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03f00fff20fc8ff2000c0f233c8fcd0f373cdff37cf2
noncomputable def c2869trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcfccfff3ffc3f0cfc03f3c0ff0330fcf3f
noncomputable def c2869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c2869trl c2869trr
noncomputable def c2869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2869tl c2869tr
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2869t⟩
theorem c2869tll_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869tll.values = true := by
  decide +kernel
theorem c2869tlr_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869tlr.values = true := by
  decide +kernel
theorem c2869tl_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2869tll c2869tlr (by decide +kernel) c2869tll_closed c2869tlr_closed
theorem c2869trl_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869trl.values = true := by
  decide +kernel
theorem c2869trr_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869trr.values = true := by
  decide +kernel
theorem c2869tr_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c2869trl c2869trr (by decide +kernel) c2869trl_closed c2869trr_closed
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2869tl c2869tr (by decide +kernel) c2869tl_closed c2869tr_closed
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 14914319257
noncomputable def c2870tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccffc3c0cf333cf000c3c3033c0ff0
noncomputable def c2870tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f34ccd03c700dc337ccd
noncomputable def c2870tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2870tll c2870tlr
noncomputable def c2870trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cfc330cccff233cbcf20fcbff2
noncomputable def c2870trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c2870tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2870trl c2870trr
noncomputable def c2870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2870tl c2870tr
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2870t⟩
theorem c2870tll_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tll.values = true := by
  decide +kernel
theorem c2870tlr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tlr.values = true := by
  decide +kernel
theorem c2870tl_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2870tll c2870tlr (by decide +kernel) c2870tll_closed c2870tlr_closed
theorem c2870trl_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870trl.values = true := by
  decide +kernel
theorem c2870trr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870trr.values = true := by
  decide +kernel
theorem c2870tr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2870trl c2870trr (by decide +kernel) c2870trl_closed c2870trr_closed
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2870tl c2870tr (by decide +kernel) c2870tl_closed c2870tr_closed
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 15106319257
noncomputable def c2871tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cccffc3c0cfc30cf0f3c3f3000c3c3003c0ff0
noncomputable def c2871tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc370cd003700d0c370f10fc7331ff3303103c73f1
noncomputable def c2871tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2871tll c2871tlr
noncomputable def c2871trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc330fc8ff2ffcbfcd33cb3cdf3343cd3f37cf2
noncomputable def c2871trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcfff0fc33f0cccf33fcccf3f
noncomputable def c2871tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2871trl c2871trr
noncomputable def c2871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2871tl c2871tr
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2871t⟩
theorem c2871tll_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tll.values = true := by
  decide +kernel
theorem c2871tlr_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tlr.values = true := by
  decide +kernel
theorem c2871tl_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2871tll c2871tlr (by decide +kernel) c2871tll_closed c2871tlr_closed
theorem c2871trl_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871trl.values = true := by
  decide +kernel
theorem c2871trr_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871trr.values = true := by
  decide +kernel
theorem c2871tr_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2871trl c2871trr (by decide +kernel) c2871trl_closed c2871trr_closed
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2871tl c2871tr (by decide +kernel) c2871tl_closed c2871tr_closed
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 15170319257
noncomputable def c2872tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33ff0f033f0c33c3cf000c3c30fcc0ff0
noncomputable def c2872tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdcfc700dccc40f1c3c730d
noncomputable def c2872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c2872tll c2872tlr
noncomputable def c2872trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccff2ffc8c3333cbcf2cf34fcdff343f2
noncomputable def c2872trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0cfcf3f3ccff33f0fff3f
noncomputable def c2872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2872trl c2872trr
noncomputable def c2872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2872tl c2872tr
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2872t⟩
theorem c2872tll_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tll.values = true := by
  decide +kernel
theorem c2872tlr_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tlr.values = true := by
  decide +kernel
theorem c2872tl_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c2872tll c2872tlr (by decide +kernel) c2872tll_closed c2872tlr_closed
theorem c2872trl_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872trl.values = true := by
  decide +kernel
theorem c2872trr_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872trr.values = true := by
  decide +kernel
theorem c2872tr_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2872trl c2872trr (by decide +kernel) c2872trl_closed c2872trr_closed
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2872tl c2872tr (by decide +kernel) c2872tl_closed c2872tr_closed
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 15234319257
noncomputable def c2873tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc3f3f00ffc3f0f0000c3f0303c3c033f0
noncomputable def c2873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3433cd3cf34f0cd3c033c031003c7f0cd
noncomputable def c2873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c2873tll c2873tlr
noncomputable def c2873trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc0cf200fc8f0f20ff34ffcdfff37f0f2
noncomputable def c2873trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcff3fffcfc0f3f0ccfcf33ffccfc3f3f
noncomputable def c2873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2873trl c2873trr
noncomputable def c2873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2873tl c2873tr
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2873t⟩
theorem c2873tll_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tll.values = true := by
  decide +kernel
theorem c2873tlr_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tlr.values = true := by
  decide +kernel
theorem c2873tl_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c2873tll c2873tlr (by decide +kernel) c2873tll_closed c2873tlr_closed
theorem c2873trl_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873trl.values = true := by
  decide +kernel
theorem c2873trr_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873trr.values = true := by
  decide +kernel
theorem c2873tr_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2873trl c2873trr (by decide +kernel) c2873trl_closed c2873trr_closed
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 2) c2873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2873tl c2873tr (by decide +kernel) c2873tl_closed c2873tr_closed
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 14111143257
noncomputable def c2874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03c7c3d33f7c0cc0c4cf000c3c30f3c3c31
noncomputable def c2874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3f33ffc3f0cfcf3f0fc8ccefff4cf2f3cbcce
noncomputable def c2874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2874tl c2874tr
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2874t⟩
theorem c2874tl_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tl.values = true := by
  decide +kernel
theorem c2874tr_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tr.values = true := by
  decide +kernel
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2874tl c2874tr (by decide +kernel) c2874tl_closed c2874tr_closed
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 14088751257
noncomputable def c2875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3f233cbcf2f0380f133f7c0c00c3c30c0c7cfd
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2875t⟩
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  decide +kernel
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 14101551257
noncomputable def c2876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccff0fc8cf2f3cbc0e33f703103c4c0c00c3c30f033cfd
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2876t⟩
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  decide +kernel
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 14111151257
noncomputable def c2877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fccfff03bcf20fc8c3ff3f40f133f7c0c00c3c30c0c4cf2
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2877t⟩
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  decide +kernel
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 14117551257
noncomputable def c2878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3f233cbcf2f0f80f133f7c0c00c3c30c0c7cfd
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2878t⟩
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  decide +kernel
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 14136751257
noncomputable def c2879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f33fc3f233cbcf2f0f80f133f7c0c00c3c30c0c7cfd
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2879t⟩
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 1) c2879t.values = true := by
  decide +kernel
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 14143151257
noncomputable def c2880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0fbcf20fcbc3ff3f40f133f7c0c00c3c30c0c4cf2
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2880t⟩
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  decide +kernel
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 14082359257
noncomputable def c2881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fccff33cbcf20fc80f133f7c0c00c3c30c0c7cfd
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2881t⟩
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  decide +kernel
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 14082375257
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1c0c40f13f33ccc0f33fccffc03f03fc0cf000c3c30f3c3c0c
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff0fc8cf2f3cbc3f3ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 14111183257
noncomputable def c2883tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffccf00c4f0ccfffc0f00c3cf33f3f00ffc033f0000c3f0303cfc0fff0
noncomputable def c2883tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f7c3fdf00f7c0fd3c3f40ff13ffc4f3f13c3c7f0f1fcfc7fff1
noncomputable def c2883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2883tll c2883tlr
noncomputable def c2883trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc833ce3c3cbf0f200fc83ffd3fff40ffd3cff7f3fdf3ff7fffd
noncomputable def c2883trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3fff3fcffff3f0c3fff03f03cfcffcefcf383fcefff383f3f
noncomputable def c2883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c2883trl c2883trr
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2883t⟩
theorem c2883tll_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tll.values = true := by
  decide +kernel
theorem c2883tlr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tlr.values = true := by
  decide +kernel
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2883tll c2883tlr (by decide +kernel) c2883tll_closed c2883tlr_closed
theorem c2883trl_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883trl.values = true := by
  decide +kernel
theorem c2883trr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883trr.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c2883trl c2883trr (by decide +kernel) c2883trl_closed c2883trr_closed
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 2) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 14143191257
noncomputable def c2884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f2fc3f4f0f2f03f400f1303f4f0fdfcf3033cc3cf30f00c000c3f030fc033c031
noncomputable def c2884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf0fffc3fc3ffffc0fcf3fefcffbf3f20cfc8f3f20cff830ff
noncomputable def c2884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2884tl c2884tr
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2884t⟩
theorem c2884tl_closed : every (GhostNGram.checkLocal c2884M c2884S 2) c2884tl.values = true := by
  decide +kernel
theorem c2884tr_closed : every (GhostNGram.checkLocal c2884M c2884S 2) c2884tr.values = true := by
  decide +kernel
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 2) c2884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2884tl c2884tr (by decide +kernel) c2884tl_closed c2884tr_closed
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 14466399257
noncomputable def c2885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d33f40f1f333031c3c4f0cfc33c0c00c3c300c30ccc
noncomputable def c2885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0fffff2330c3f233cbcf23fcbcc3
noncomputable def c2885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2885tl c2885tr
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2885t⟩
theorem c2885tl_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tl.values = true := by
  decide +kernel
theorem c2885tr_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885tr.values = true := by
  decide +kernel
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2885tl c2885tr (by decide +kernel) c2885tl_closed c2885tr_closed
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 14530399257
noncomputable def c2886tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf330fcc3c33f0c3333ff03033f3000c3c30f3c3c0c
noncomputable def c2886tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf70fd0cf733d3cf70f1cfc7331c0c433103c703d
noncomputable def c2886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2886tll c2886tlr
noncomputable def c2886trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc30fc8ff2ffc80f233c8ffdf3f73fdfff7cf2
noncomputable def c2886trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcf3ffcfcc3f3f0ffc3f0fc0ff
noncomputable def c2886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2886trl c2886trr
noncomputable def c2886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2886tl c2886tr
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2886t⟩
theorem c2886tll_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tll.values = true := by
  decide +kernel
theorem c2886tlr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tlr.values = true := by
  decide +kernel
theorem c2886tl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2886tll c2886tlr (by decide +kernel) c2886tll_closed c2886tlr_closed
theorem c2886trl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886trl.values = true := by
  decide +kernel
theorem c2886trr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886trr.values = true := by
  decide +kernel
theorem c2886tr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2886trl c2886trr (by decide +kernel) c2886trl_closed c2886trr_closed
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2886tl c2886tr (by decide +kernel) c2886tl_closed c2886tr_closed
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 15106399257
noncomputable def c2887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40fdc3f43f1c0c40f1c0f4fccf3303ccf030030f0c03f03333fcc
noncomputable def c2887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0fcff3ffcccfff3cc3f233cccf20ff73fdf3c83f3
noncomputable def c2887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2887tl c2887tr
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2887t⟩
theorem c2887tl_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tl.values = true := by
  decide +kernel
theorem c2887tr_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tr.values = true := by
  decide +kernel
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2887tl c2887tr (by decide +kernel) c2887tl_closed c2887tr_closed
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 15170399257
noncomputable def c2888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfdc0f40f10fc70fdff33ccc3f33c0c00c3c303333031
noncomputable def c2888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0fcff3ffcccfff3cc3f233cccf23ff7ffdf3c83f3
noncomputable def c2888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2888tl c2888tr
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2888t⟩
theorem c2888tl_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888tl.values = true := by
  decide +kernel
theorem c2888tr_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888tr.values = true := by
  decide +kernel
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2888tl c2888tr (by decide +kernel) c2888tl_closed c2888tr_closed
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 14149447277
noncomputable def c2889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30320fcb0f133c7cf103330cc00c3030f0300f1
noncomputable def c2889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fffce300ccff0f3b3ce3fcbff20038fce
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2889t⟩
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tl.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tr.values = true := by
  decide +kernel
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 14155847277
noncomputable def c2890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcbcf100cb03203c70f100c3030f030cf1
noncomputable def c2890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfceff38c03c3383ceffc800e033b3ce
noncomputable def c2890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2890tl c2890tr
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2890t⟩
theorem c2890tl_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tl.values = true := by
  decide +kernel
theorem c2890tr_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tr.values = true := by
  decide +kernel
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2890tl c2890tr (by decide +kernel) c2890tl_closed c2890tr_closed
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 14159047277
noncomputable def c2891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cf1f3c7032f0300f100c303030330f1
noncomputable def c2891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccff3f3bfceffc83cecf38c03
noncomputable def c2891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2891tl c2891tr
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2891t⟩
theorem c2891tl_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tl.values = true := by
  decide +kernel
theorem c2891tr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tr.values = true := by
  decide +kernel
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2891tl c2891tr (by decide +kernel) c2891tl_closed c2891tr_closed
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 14171847277
noncomputable def c2892tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc83f32cc3c4c032f00cbc0cc003c4f00c000c0c0303033030f1
noncomputable def c2892tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf0c30ffcc00c33c33cf0c03ce30f3803f23fccbff32c003bc3ce
noncomputable def c2892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2892tl c2892tr
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2892t⟩
theorem c2892tl_closed : every (GhostNGram.checkLocal c2892M c2892S 2) c2892tl.values = true := by
  decide +kernel
theorem c2892tr_closed : every (GhostNGram.checkLocal c2892M c2892S 2) c2892tr.values = true := by
  decide +kernel
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 2) c2892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2892tl c2892tr (by decide +kernel) c2892tl_closed c2892tr_closed
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 14187847277
noncomputable def c2893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2c0cbc320fcb0f133c7c0c00c303003c7cf1
noncomputable def c2893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe300fc030ffb3fef0f8cfef3f8ffe
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2893t⟩
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tl.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tr.values = true := by
  decide +kernel
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 14191047277
noncomputable def c2894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233c7cf1c0c80f100c3030f0330f1
noncomputable def c2894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff8c0333ff3fe3fcbff20ff8ffe
noncomputable def c2894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2894tl c2894tr
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2894t⟩
theorem c2894tl_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894tl.values = true := by
  decide +kernel
theorem c2894tr_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894tr.values = true := by
  decide +kernel
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2894tl c2894tr (by decide +kernel) c2894tl_closed c2894tr_closed
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 14207047277
noncomputable def c2895tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf330cc3333cccc033c0c00c303000300cc
noncomputable def c2895tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcb0320fcb3f233c7cf1ff300f1c3c4032
noncomputable def c2895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2895tll c2895tlr
noncomputable def c2895trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330fffe300c0c30ffb3fec0f80fec3f8ffe
noncomputable def c2895trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffff0ccff0f0f3c33f0fcff
noncomputable def c2895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c2895trl c2895trr
noncomputable def c2895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2895tl c2895tr
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2895t⟩
theorem c2895tll_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tll.values = true := by
  decide +kernel
theorem c2895tlr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tlr.values = true := by
  decide +kernel
theorem c2895tl_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2895tll c2895tlr (by decide +kernel) c2895tll_closed c2895tlr_closed
theorem c2895trl_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895trl.values = true := by
  decide +kernel
theorem c2895trr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895trr.values = true := by
  decide +kernel
theorem c2895tr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c2895trl c2895trr (by decide +kernel) c2895trl_closed c2895trr_closed
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2895tl c2895tr (by decide +kernel) c2895tl_closed c2895tr_closed
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 14210255277
noncomputable def c2896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f13337ccdf03303100c3c30c0300f1
noncomputable def c2896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc03f0fccffcfc8ff233cbcf20fcbff2
noncomputable def c2896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2896tl c2896tr
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2896t⟩
theorem c2896tl_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tl.values = true := by
  decide +kernel
theorem c2896tr_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896tr.values = true := by
  decide +kernel
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2896tl c2896tr (by decide +kernel) c2896tl_closed c2896tr_closed
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 14210263277
noncomputable def c2897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f2c034ccdf33703103c7c0c00c3c3000c70f1
noncomputable def c2897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc0330ffc3fcfc8ff233cbcf20fcbff2
noncomputable def c2897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2897tl c2897tr
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2897t⟩
theorem c2897tl_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tl.values = true := by
  decide +kernel
theorem c2897tr_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897tr.values = true := by
  decide +kernel
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2897tl c2897tr (by decide +kernel) c2897tl_closed c2897tr_closed
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 14210279277
noncomputable def c2898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33703203370cd333703103c7c3000c0c30f0330f1
noncomputable def c2898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc03fc0ffc3f3fcbff2f3c83f2cfc8c03
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2898t⟩
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tl.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898tr.values = true := by
  decide +kernel
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 14210295277
noncomputable def c2899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0cb0f1c0c40f1333730c3c33c0c00c3c300c33f0c
noncomputable def c2899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff300cc3ff0ff3f23fcbcf2c3c8cf20fcbff2
noncomputable def c2899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2899tl c2899tr
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2899t⟩
theorem c2899tl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tl.values = true := by
  decide +kernel
theorem c2899tr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tr.values = true := by
  decide +kernel
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2899tl c2899tr (by decide +kernel) c2899tl_closed c2899tr_closed
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 14210335277
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4cfdf3f703100c3c30f0300f1
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300fc3f33fcff2f3c83f2cfcbff2
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 14210359277
noncomputable def c2901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4cfdf3f703100c3c30f0300f1
noncomputable def c2901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300fc3f33fcff2f3c83f2cfcbff2
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2901t⟩
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  decide +kernel
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 14274247277
noncomputable def c2902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3fcbff2300f0320fc80f100c3c0cc3c73f2
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2902t⟩
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  decide +kernel
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 14338247277
noncomputable def c2903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc00fff2000cc03cfcb0320fc80f100c3c0cc3c4ff2
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2903t⟩
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  decide +kernel
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 14466247277
noncomputable def c2904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff300ccff3fc83f2cfcbff200c80f1c3c700c00c000cf033032
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2904t⟩
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  decide +kernel
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 14530255277
noncomputable def c2905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffffcb3f23fc8c03c0c800dc0340f100c3c0cc3c43f2
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2905t⟩
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  decide +kernel
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 14530263277
noncomputable def c2906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33400dc034ccd00c40f100c3c30f0330f1
noncomputable def c2906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc0330fccffcfc8ff203cb0f20fcbff2
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2906t⟩
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  decide +kernel
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 14530271277
noncomputable def c2907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff300ccff3fc83f2cfcbff200c800dc0340f100c3c0cc3c7032
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2907t⟩
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  decide +kernel
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 14530279277
noncomputable def c2908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30323337ccd033400dc0370cd03c4031c0c7c3000c0c30f0330f1
noncomputable def c2908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffc0fcc0300fcc3fffcb3f23fcbcf2c3c8cf20fc8003
noncomputable def c2908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2908tl c2908tr
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2908t⟩
theorem c2908tl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tl.values = true := by
  decide +kernel
theorem c2908tr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tr.values = true := by
  decide +kernel
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2908tl c2908tr (by decide +kernel) c2908tl_closed c2908tr_closed
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 14530295277
noncomputable def c2909t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0c3fc03f2f00c800f2cc00c00f1f0034f00c000c0f03000c3030cd
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3f00), c2909t⟩
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 2) c2909t.values = true := by
  decide +kernel
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 14530319277
noncomputable def c2910tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf1c5f0f40004991c5500011c20a04ef5000891d000e89330f400aa24c8e0002b1c5e380077b238ba000000000600077800050c01df78e2e800000003281
noncomputable def c2910tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x62f8a9f01de04498ac0038003797000f1c21e5c0004998a9f7a8e000100c00032384033bd40000e08000006538200018414e080005e38403
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103750741) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x178e191c471702258bc64c8a24c8e1000200018000), (unpackWindows 4 3 5 0x1de77a80038000), c2910t⟩
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910tl.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910tr.values = true := by
  decide +kernel
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 2) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103750741) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 14530335277
noncomputable def c2911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c403dc0f7c0c00c0c3030300f1
noncomputable def c2911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc0333fcff2c0c83f2cfcbff2
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2911t⟩
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tl.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tr.values = true := by
  decide +kernel
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 14530351277
noncomputable def c2912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0f4c3df0f70f100c3c0c03c403d
noncomputable def c2912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300fc0333fcff2f0c83f2cfcbff2
noncomputable def c2912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2912tl c2912tr
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2912t⟩
theorem c2912tl_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tl.values = true := by
  decide +kernel
theorem c2912tr_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tr.values = true := by
  decide +kernel
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2912tl c2912tr (by decide +kernel) c2912tl_closed c2912tr_closed
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 14530359277
noncomputable def c2913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffffcb3f23fc8c03c0c803dc0f40f100c3c0cc3c43f2
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2913t⟩
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  decide +kernel
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 14597447277
noncomputable def c2914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc03bff20038c03cfcb0320fc80f100c3c0cc3c4ff2
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2914t⟩
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  decide +kernel
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 14603847277
noncomputable def c2915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff300ccff0038ff2ffcb00e0fc8032c0c80f100c3c0cc3c73f2
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2915t⟩
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  decide +kernel
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 14607047277
noncomputable def c2916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fcc0333ff00effc800e000f3f2c0c83f2c3c4030f0300f100c8ff2
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2916t⟩
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  decide +kernel
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 14619847277
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8c32f0c83f2c3c403200c3c0c03c7032
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300fc0333fcc0effc800ec03bc0e
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 14635847277
noncomputable def c2918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f230cbc320fcb0f100c3c0c03c7032
noncomputable def c2918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff300fc0333fcc3effc803ec0fbc3e
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2918t⟩
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tl.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tr.values = true := by
  decide +kernel
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 14639047277
noncomputable def c2919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0fbff200f8c03cfcb0320fc80f100c3c0cc3c4ff2
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2919t⟩
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  decide +kernel
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 14658255277
noncomputable def c2920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c40cdc337c0c00c0c3000300f1
noncomputable def c2920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff00ff03f33ffff20fcb3f23fc8c03
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2920t⟩
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tl.values = true := by
  decide +kernel
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tr.values = true := by
  decide +kernel
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 14658263277
noncomputable def c2921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cd003700dc33403103c7c3000c0c30f0330f1
noncomputable def c2921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff00ff03f30fcff2ffc83f203cb0f2cfc8c03
noncomputable def c2921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2921tl c2921tr
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2921t⟩
theorem c2921tl_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tl.values = true := by
  decide +kernel
theorem c2921tr_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tr.values = true := by
  decide +kernel
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2921tl c2921tr (by decide +kernel) c2921tl_closed c2921tr_closed
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 14658279277
noncomputable def c2922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80cdc3340f100c0c30f0330f1
noncomputable def c2922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03f33fcc03cfc8ff2ffc803f
noncomputable def c2922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2922tl c2922tr
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2922t⟩
theorem c2922tl_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tl.values = true := by
  decide +kernel
theorem c2922tr_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tr.values = true := by
  decide +kernel
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2922tl c2922tr (by decide +kernel) c2922tl_closed c2922tr_closed
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 14658295277
noncomputable def c2923tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c30f00c00c33030c3ccc0f0f0000c330303c0c0fcf0
noncomputable def c2923tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33430cdcc3343ccd003c700f103c330f0cf3c33c0cd
noncomputable def c2923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c2923tll c2923tlr
noncomputable def c2923trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fcb0cf2f33c803f2c03cbc0f2ccf37c032003c80cf2
noncomputable def c2923trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3fc30ffcc3fc3cffcc0fc333fcc00fc03f0c0ff333f
noncomputable def c2923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246770) c2923trl c2923trr
noncomputable def c2923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2923tl c2923tr
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 6 3 2 0x3f30fcc00), c2923t⟩
theorem c2923tll_closed : every (GhostNGram.checkLocal c2923M c2923S 2) c2923tll.values = true := by
  decide +kernel
theorem c2923tlr_closed : every (GhostNGram.checkLocal c2923M c2923S 2) c2923tlr.values = true := by
  decide +kernel
theorem c2923tl_closed : every (GhostNGram.checkLocal c2923M c2923S 2) c2923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c2923tll c2923tlr (by decide +kernel) c2923tll_closed c2923tlr_closed
theorem c2923trl_closed : every (GhostNGram.checkLocal c2923M c2923S 2) c2923trl.values = true := by
  decide +kernel
theorem c2923trr_closed : every (GhostNGram.checkLocal c2923M c2923S 2) c2923trr.values = true := by
  decide +kernel
theorem c2923tr_closed : every (GhostNGram.checkLocal c2923M c2923S 2) c2923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246770) c2923trl c2923trr (by decide +kernel) c2923trl_closed c2923trr_closed
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 2) c2923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2923tl c2923tr (by decide +kernel) c2923tl_closed c2923tr_closed
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 14658319277
noncomputable def c2924tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bd40000e080005ab1b4d3bd40056d34003d6d5b6501f20adaac0009d6d58d800000000600077800050c7aa60002a800000003281
noncomputable def c2924tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf5b332fcef5000899f00016ada67c07782b662b00011b2100c00056364037a8e000100c00021084030001642100c0038003797
noncomputable def c2924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2924tl c2924tr
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x15b5636adaa0056d58c6c8b21084200018000), (unpackWindows 4 3 5 0x1de77a80038000), c2924t⟩
theorem c2924tl_closed : every (GhostNGram.checkLocal c2924M c2924S 2) c2924tl.values = true := by
  decide +kernel
theorem c2924tr_closed : every (GhostNGram.checkLocal c2924M c2924S 2) c2924tr.values = true := by
  decide +kernel
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 2) c2924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2924tl c2924tr (by decide +kernel) c2924tl_closed c2924tr_closed
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 14658335277
noncomputable def c2925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f7c0c00c0c3030300f1
noncomputable def c2925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03f33fcc03cfc8ff2ffc803f
noncomputable def c2925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2925tl c2925tr
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2925t⟩
theorem c2925tl_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tl.values = true := by
  decide +kernel
theorem c2925tr_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tr.values = true := by
  decide +kernel
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2925tl c2925tr (by decide +kernel) c2925tl_closed c2925tr_closed
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 14658359277
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdc0c80fdc3f4cfdf0300f100c0c30f0c30f1
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff300c03fcfc8ff2ffcb03f
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 14658391277
noncomputable def c2927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80fdc3f40f100c0c30f0330f1
noncomputable def c2927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03f33fcc03cfc8ff2ffc803f
noncomputable def c2927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2927tl c2927tr
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2927t⟩
theorem c2927tl_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tl.values = true := by
  decide +kernel
theorem c2927tr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tr.values = true := by
  decide +kernel
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2927tl c2927tr (by decide +kernel) c2927tl_closed c2927tr_closed
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 14786255277
noncomputable def c2928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c0c00c3c30c0300f1
noncomputable def c2928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3333fcff2c0c83f2cfcbff2
noncomputable def c2928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2928tl c2928tr
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2928t⟩
theorem c2928tl_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tl.values = true := by
  decide +kernel
theorem c2928tr_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tr.values = true := by
  decide +kernel
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2928tl c2928tr (by decide +kernel) c2928tl_closed c2928tr_closed
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 14786263277
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb00d3337ccd00c40f100c3c30f0330f1
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ccc3f33fcff2c3c83f2cfcbff2
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 14786279277
noncomputable def c2930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdf0300f100c0c30f0c30f1
noncomputable def c2930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff00ff03f33ffff20fcb3f23fc8c33
noncomputable def c2930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2930tl c2930tr
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2930t⟩
theorem c2930tl_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tl.values = true := by
  decide +kernel
theorem c2930tr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tr.values = true := by
  decide +kernel
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2930tl c2930tr (by decide +kernel) c2930tl_closed c2930tr_closed
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 14786295277
noncomputable def c2931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337f0c03c70f10c3330c00c3c30f030f0c
noncomputable def c2931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3330fccffcfc8ff203cb0f20fcbff2
noncomputable def c2931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2931tl c2931tr
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2931t⟩
theorem c2931tl_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tl.values = true := by
  decide +kernel
theorem c2931tr_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tr.values = true := by
  decide +kernel
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2931tl c2931tr (by decide +kernel) c2931tl_closed c2931tr_closed
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 14786319277
noncomputable def c2932tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc333f03cfc330f0000c0f0300c3c033f0
noncomputable def c2932tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3430cdcc334f00ccffc0fff0fffc000f1
noncomputable def c2932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c2932tll c2932tlr
noncomputable def c2932trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cfc03200fcb3fcd03f37cfcd0ff34ffcd
noncomputable def c2932trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc3f3fcfcfc0f3f3fccc033ff0cffcf3f
noncomputable def c2932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c2932trl c2932trr
noncomputable def c2932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c2932tl c2932tr
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3f00), c2932t⟩
theorem c2932tll_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tll.values = true := by
  decide +kernel
theorem c2932tlr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tlr.values = true := by
  decide +kernel
theorem c2932tl_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c2932tll c2932tlr (by decide +kernel) c2932tll_closed c2932tlr_closed
theorem c2932trl_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trl.values = true := by
  decide +kernel
theorem c2932trr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trr.values = true := by
  decide +kernel
theorem c2932tr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c2932trl c2932trr (by decide +kernel) c2932trl_closed c2932trr_closed
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c2932tl c2932tr (by decide +kernel) c2932tl_closed c2932tr_closed
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 14786335277
noncomputable def c2933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff30cccff3fc83f2cfcbff2f3f70f133f7c0c00c3c3003c7032
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2933t⟩
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  decide +kernel
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 14786359277
noncomputable def c2934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffff2cfc8ff230cf03233f7cfd03c4030f0c3c0cc3c43f2
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2934t⟩
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  decide +kernel
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
