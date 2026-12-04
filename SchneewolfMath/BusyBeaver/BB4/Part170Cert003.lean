import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c153M : Machine 4 := unpackMachine4 143461337
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x33951e12db8736c03c3680b951e12db86e54784b6e14ea800781400000000600aa400078146d90001e05005500f0da0
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb9cc25bca9000a786f2a405cc25bca97373096f2a400000032812a900000a05b64000028153aa0000a072a70000a9d
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3480803543380) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c80f056e754a0000e08002800050e539a0002c794828000382ce73096f2a72a700076c1539a786f366c828000382
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce5403c1d2cb9500077436e54001dd0c05500004032e7278495b9b9c9e1256ece7278495b9cdb0000403
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983336351086) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1897505602729) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c2403c00038000), (unpackWindows 17 3 5 0x67396e725ce5cdc80b9736ca7572a729cdce54dca8b9500aa6d9055200028000), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3480803543380) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983336351086) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1897505602729) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 143469337
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c400f1c03c70cf1c0333c330003330330000c0033030cc30031
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030ff30eccc38f30e3000c30320c03bfcf1cf3c4fcf1c00f4330e
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 143501337
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf1033c70cf1303c400f1c03c7c0f1c0333c330003330330000c0033030cc30031
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0c33000cc0c33cc38330eccc3bf30e0c03b003d0c0c8fcf10f3c73cf1ff3c7300e
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 143517337
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c400f1c03c70cf1c0333c330003330330000c0033030cc30031
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030ff30eccc38f30e3000c30320c03bfcf1cf3c4fcf1c00f4330e
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 143437357
noncomputable def c157tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcc30f300fccc3f3003cc000c000ccc033303cc
noncomputable def c157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc70f3133cc4c331c00c40331c0cc40f31
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c157tll c157tlr
noncomputable def c157trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcb30f20cfc83032c03c40f0dc3c3430f2
noncomputable def c157trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3300c0c03c300c300e0ffcb3ff23ffc8c003
noncomputable def c157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c157trl c157trr
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c157t⟩
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tll.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlr.values = true := by
  decide +kernel
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157trl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trl.values = true := by
  decide +kernel
theorem c157trr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trr.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c157trl c157trr (by decide +kernel) c157trl_closed c157trr_closed
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 143517357
noncomputable def c158tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcc30f300fccc3f3003cc000c000ccc033303cc
noncomputable def c158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc70f3133cc4c331c00c40331c0cc40f31
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c158tll c158tlr
noncomputable def c158trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcb30f20cfc83032c03c40f3dc3cf430f2
noncomputable def c158trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3330c0cc3c330c300e0ffcb3ff23ffc8c003
noncomputable def c158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c158trl c158trr
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c158t⟩
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tll.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlr.values = true := by
  decide +kernel
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158trl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trl.values = true := by
  decide +kernel
theorem c158trr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trr.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c158trl c158trr (by decide +kernel) c158trl_closed c158trr_closed
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 143381377
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24aa437993d92a8001df05f6400002810000000ca040004379915000a786f2c15479e1bcd800000000600ac400078147d90001e050ac40000281
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x560000403a3ec000100d5478000b1e015803c368a8fb00f0da2620a0000e0ac8280003825524786d59412500f0a6da49403c29b4002800060e
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2447488357) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c3603c00038000), (unpackWindows 12 3 5 0xa3ed25515490012551e02b2925024a7d9056200028000), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2447488357) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 143413377
noncomputable def c160tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d74c1d059f503143c74216d81d74c85b49f5075d31084a7d40574c85b49f5015d3074167d4000051d085b3000531084a7d4053080001d0140000000000c00000085b483003d82000074050574c42129f50
noncomputable def c160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x15d4167dd3115d75059f74c4575d6d27dd3175d76129f74c4015d6d27dd3175d75b49f74c4000584a7dd3100576129f74c400006d20c5013d8200000140400000000c50100001085b4854575d84a7dd31
noncomputable def c160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91293824845057) c160tll c160tlr
noncomputable def c160trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x143d80074212200575084a31f8c50f0000181e0001400003038000585b48c0e0053001d08489d314007416853081400001c0853141d084a6d74c51085b48f5d3140001cf4174c50742129b5820500000702
noncomputable def c160trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x75d31085b512dd74c0074145b15d30742150add74c1d08542b00531085b512dd75d1d058c7e005300000200dd75d85b48c7e75d75084a31f8575d85b48c7e15d74741631f943d800000803
noncomputable def c160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96058052086910) c160trl c160trr
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 518270505966897) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x1d085085b1d05a16d200741084a0001c0000), (unpackWindows 13 3 6 0x1d75d15d74015d50f61d3143143dd74c15d30014c3d8205308000140000), c160t⟩
theorem c160tll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tll.values = true := by
  decide +kernel
theorem c160tlr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlr.values = true := by
  decide +kernel
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91293824845057) c160tll c160tlr (by decide +kernel) c160tll_closed c160tlr_closed
theorem c160trl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trl.values = true := by
  decide +kernel
theorem c160trr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trr.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96058052086910) c160trl c160trr (by decide +kernel) c160trl_closed c160trr_closed
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 518270505966897) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 143461377
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26bac3799bd9aea001df05f6400002810000000ca040004379995000a786f2c17579e1bcd800000000600ac400078147d90001e050ac40000281
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x560000403abec000100d7578000b1e015803c368aafb00f0da2620a0000e0ac8280003825d66786d79413580f0aedacd603c2bb4002800060e
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2581706213) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c3603c00038000), (unpackWindows 12 3 5 0xabed35d575980135d5e02b2b35826b7d9056200028000), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2581706213) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 143517377
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5671b5b000159bd00c0005671b23015403b2a894828000382000a000143805500004030010cace2f400000032810000cacde540029d959a800000000600aa400076142a900000a0400b32b38c5
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d95656603b00038000), (unpackWindows 4 3 5 0x15455200028000), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 143365397
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03303b0030c0c0f1c3c70cc00c00cc00c4c32
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 143413437
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x36cb00707cc2ed8002bb619678003ac001583ac3a818878003ac02b1001c1f336cb000799462260003272d3c80001800000000060113c80001802b10001e6519698000c9c
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdef605776c405d8d5ddb1db2c000143405d815ddb12ef605776c4ac40000281db2c0000a04bb60eb0ed82ed801abb637b6006aed8ded83ac3b600000003281
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3828426518232) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x620a0000e099628000382db2c000d555889800386565a6000e1977bdd61ddb12b1001d60f405dd61ddb1def635776c4002d61ddb12ef758776c76cb007583d
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ed801d6d0f7b60075b430158000100f7b60000b2bded8000ecac05d8eb06762ef63ac19d8bbd806a6762ef600299db7bd800a676def601a99db7bd8eb0676
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806796778929) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3a8eb000d400280018000), (unpackWindows 12 3 5 0xdef65dec05ded9665a6c44f7b6176c015856200028000), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3828426518232) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806796778929) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 143493437
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f3f4c32303b0f1fff003103c4cfd
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 23183365497
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x520a0000e08002800050e00019a8ca04aa400002810000000ca04002e6b79a901540cd6e80000663579400011cd5e5000067351800000000060000047351802a90001de50002e6357cc
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4739ab22a9000458f80006639ab201679cc6aa8aa40019ab2000b98e6ac8002c731aaa01671cc6aa80028331aaa000b1cd5438002e73550e01660cc6aa8002e731aaa
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 674452750) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x199cc731c0566731cc700191cc731c0060331cc701580cc731c0564731cc7521e000227c059e73555e0154000100c059833555e000b98c58f8000473163e01671cd55794860000cc7
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5547398d72cd51ce635cb3566398d72cd4006635c05566398d7001f98e635c007e7318d7015f9cc635c007c7318d7001e0cc635c05783318d7015f1cc635c05500198d7
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1717804231) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107157054) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x239ce63900339cd639a8335ce631cc41988000), (unpackWindows 5 3 5 0xb3015455200028000), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 674452750) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1717804231) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107157054) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 1423365537
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c3f0f0fc3003cf03c003f0000c30030303c303f0
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f10cfc733f13cfc4c0f1c00c400f1c03c7c0f1
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03bfff10c0c8300e0ffc73ff1c3fc4cff1f3fc4fff1
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cf3000fc00f3033cf3cefc33833ceccf3bf3ce
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 3983365537
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff1c3fc4cff1c03c70031003c40ff1c03f3c3f0003f303f0000c003f030fc00031
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf0000cf3cefcf38c0030cf3b000e0c03bfff1cffc4fff10c0cb33ce
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 5263365537
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff1c3fc4cff1c03c70031003c40ff1c03f3c3f0003f303f0000c003f030fc00031
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf3000ff3ce0000f000fccf38300e0cf3bfff1cffc4fff10c0c8f3ce
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 9103365537
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa7abdf100003eaf794015403be680aa40007794000000006000003def180000157bc60000055ef794
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb57b22a405880ec8a9000af7b22a40000003281000af7d5f10002d5f57c42a900000a040003de3281
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23757543364) c170tll c170tlr
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x154fabd8fc05555ef63f01547abd8fcb15000763f016203bd53805500004030154f7bd8fc0589eafab20162f7beac8058d5efab2000b57bd4394828000382000a0001438002bdef50e2c62001eac8058beafab2
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702494889) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afabdf501eafabcf57d5ef7bde03bc0038000), (unpackWindows 5 3 5 0xb1015455200028000), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23757543364) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702494889) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 10383365537
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1378ca040029df58a90000000ca040029d937c42a900000a040003de32810001364de50000326f7940000f64de50000326f180000000006000004def1802a90001de5005500efaa0
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x553d9363f0155364d8fc055326f63f0154000100cb15000763f0154764d8fc002cdec9aa000ac9b26a8002b26f50e000a0001438002cdef50e016203b26a805880ef556
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1409420362626) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1364dec99d9364df37bc077b26c9bd803b00038000), (unpackWindows 5 3 5 0xb1015455200028000), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1409420362626) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 11663365537
noncomputable def c172tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c400fcc03f0c3f0000c003f0c0fc3c3f0
noncomputable def c172tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc4cff1f3fc40ff1c03c4c0f1f03c70ff1
noncomputable def c172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c172tll c172tlr
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033ff3033033f33033000c33033cc0cf3ce0cf3b33ce0c038fff1fffc43032cc03bf3ce
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c172t⟩
theorem c172tll_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tll.values = true := by
  decide +kernel
theorem c172tlr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tlr.values = true := by
  decide +kernel
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c172tll c172tlr (by decide +kernel) c172tll_closed c172tlr_closed
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 16783365537
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fc7cff103fc400f1c03c70ff1c03f3c3f0003f303f0000c003f030fc30031
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03fff3ceccf38f3ce3000c300ecc03bfff1cffc4fff10c0c833ce
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 21903365537
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1003f300fcc00c4c3f0000c003f0c0fc3c3f0
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1fcfc40ff1c3fc733f13c3c7f0f10cfc4f3f1
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce0c03bf00e3c33bfff10ffc73ff13ffc43032
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ffc03f303fcc003ccf38f3cefcf3bc003
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 23183365537
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1378ca040029df58a90000000ca040029db37c42a900000a040003de3281000136cde50000366f7940000f6cde50000366f180000000006000004def1802a90001de5005500efaa0
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x553db36bf015536cdafc055366f6bf0154000100cb1500076bf015476cdafc002cded9aa000ad9b66a8002b66f50e000a0001438002cdef50e016203b66a805880ef556
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1409420362626) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136cded99db36cdf37bc077b66d9bda03b40038000), (unpackWindows 5 3 5 0xb1015455200028000), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1409420362626) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 1423365557
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fccec00cc0effc4c32333b3f1c3c43f100c403003f30fc03c4ff1
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 2703365557
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fccec00cc0effc4c32333b3f1c3c43f100c403003f30fc03c4ff1
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 3983365557
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c40fc00c00f0c3c30fc
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec00cc323fc7ff100c8c0e
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 5263365557
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc403100c00fcc3f00f1
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c003c00ccceffc4c32303bcce
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 11663365557
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc403100c00fcc3f3031
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc00cc03f00ccceffc4c32303bcce
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 16783365557
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffccec00cc0effc4c32333b3f1c3c43f100c403003f30fc03c4ff1
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 18063365557
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc403100c00fcc3f3031
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff003300ccceffc4c32303bcce
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 21903365557
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c403100c00fcc3f00f1
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00cc0e3fc7ff130cbc0e
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 143517577
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5671b5b000159bd00c0005671b23015403b6a894828000382000a000143805500004030010dace2f400000032810000dacde540029db59a800000000600aa400076942a900000a0400b36b38c5
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db56d6603b40038000), (unpackWindows 4 3 5 0x15455200028000), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 2) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 143373597
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f100370fc00c003c03f0031
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c330c8c0ec00f0c3
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 143381597
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3303b0cd30cb00300340f1c3c70fc00c00fc00c40cd
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 143389597
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0030038c0ec00f0cdc3c40cd00c403003f30fc03c4c32
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 143413597
noncomputable def c188tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c7c330003f300fc00cc30330000c0c030f00c0c330
noncomputable def c188tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c70cf1333c7ccf13c3c7f0f1c03c430f1cc3c40cf1
noncomputable def c188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c188tll c188tlr
noncomputable def c188trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc38300e3c03bf00e0033700cd3f3c7fcf1c00343032
noncomputable def c188trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f0c03c3c0f0cc3c3f000cc0c33cc3bf30e3000fc0c3
noncomputable def c188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c188trl c188trr
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c188t⟩
theorem c188tll_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tll.values = true := by
  decide +kernel
theorem c188tlr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tlr.values = true := by
  decide +kernel
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c188tll c188tlr (by decide +kernel) c188tll_closed c188tlr_closed
theorem c188trl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trl.values = true := by
  decide +kernel
theorem c188trr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trr.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c188trl c188trr (by decide +kernel) c188trl_closed c188trr_closed
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 2) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 143437597
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033403100c00fcc3f00f1
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f303303b0030c0cf03
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 143469597
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c00cc3230383c303f40f1c3c70fc00c00fc00c70fd
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 143517597
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c00cc3230383c303f40f1c3c70fc00c00fc00c70fd
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 143573217
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf130cc3c330c00c40330000c0c030f00c30330
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c70cf1333c7f0f10c3c730f13c3c40cf1
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00ec033430320c03b000dcf3c4fcf1ff3c400cd
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030fc0033030ff30e0cc3b330e3cc38c003
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 143589217
noncomputable def c193tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1cc3c4f0f1fc3c700f1000c30031003c430f1
noncomputable def c193tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x337fcf1c00373cf1333c7ccf10f3c4fcf1
noncomputable def c193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c193tll c193tlr
noncomputable def c193trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00e30ccbc3320c0380332300cbc0320c0cb0332
noncomputable def c193trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030fc0033030ff30e0cc3b330e3cc38c003
noncomputable def c193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c193trl c193trr
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c193t⟩
theorem c193tll_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tll.values = true := by
  decide +kernel
theorem c193tlr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlr.values = true := by
  decide +kernel
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c193tll c193tlr (by decide +kernel) c193tll_closed c193tlr_closed
theorem c193trl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trl.values = true := by
  decide +kernel
theorem c193trr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trr.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c193trl c193trr (by decide +kernel) c193trl_closed c193trr_closed
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 143597217
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03303b0030c0c0cdc3340f100c0031c3c4c32
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 2703653217
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf130fc3c3f0c00c403f0000c0c0f0f03c303f0
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc70ff133fc7f3f10cfc733f13cfc40ff1
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cec03f430320c03b003dcffc4fff1fffc400fd
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033fc00f3033ff3ce0cf3b33ce3cf38c003
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 3983653217
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff1f3fc43ff1c3fc700f103fc4cff1c00c7c3f0000c703f0000c003f030fc000f1
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf0000cf3cefcf38c0030cf3b000e0c03b00fdfffc400fd0c0cb33ce
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 5263653217
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff1f3fc43ff1c3fc700f103fc4cff1c00c7c3f0000c703f0000c003f030fc000f1
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf3000ff3ce0000f000fccf38300e0cf3b00fdfffc400fd0c0c8f3ce
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 11663653217
noncomputable def c198tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c70031003c4c3f0000c003f0c0fc3c3f0
noncomputable def c198tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc4cff1f03c40ff1c3fc7cff1
noncomputable def c198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c198tll c198tlr
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033ff3033033f33033000c33033cc0cf3ce0cf3b33ce0c03800fdc03f43032cc03bf3ce
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c198t⟩
theorem c198tll_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tll.values = true := by
  decide +kernel
theorem c198tlr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tlr.values = true := by
  decide +kernel
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c198tll c198tlr (by decide +kernel) c198tll_closed c198tlr_closed
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 16783653217
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc73ff133fc40ff1c3fc7cff1003c7c3f0c00c703f0000c003f030fc300f1
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03fff3ceccf38f3ce3000c300ecc03b00fdfffc400fd0c0c833ce
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 21903653217
noncomputable def c200tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1c00c400f1c03c4c3f0000c003f0c0fc3c3f0
noncomputable def c200tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1c3fc4cff1f3fc7f3f10cfc733f13cfc40ff1
noncomputable def c200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c200tll c200tlr
noncomputable def c200trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce0c03bf00e3c33b00fd3ffc7fff1003f43032
noncomputable def c200trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ffc03f303fcc003ccf38f3cefcf3bc003
noncomputable def c200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c200trl c200trr
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c200t⟩
theorem c200tll_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tll.values = true := by
  decide +kernel
theorem c200tlr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlr.values = true := by
  decide +kernel
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c200tll c200tlr (by decide +kernel) c200tll_closed c200tlr_closed
theorem c200trl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trl.values = true := by
  decide +kernel
theorem c200trr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trr.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c200trl c200trr (by decide +kernel) c200trl_closed c200trr_closed
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 1423661217
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fccec00cc0ec3f4c32333bff1cfc4ff1c3c403000c40f10fc40fd
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 14223661217
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c0c3000c70f1
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00cc0e03f70fd30c8cce
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 143677217
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3303b0030f0c0fdc3f40f100c0031c3c4c32
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 3983685217
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc80f2c3c83f2c3c403200c003103c4c32
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f003003c0cf0f3b3ce30380cec338003
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 7823685217
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c00f0338c0ef03b0cef3c70f133c403100c303003c4c32
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 14223733217
noncomputable def c206tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c330f0cc300310c0c00330000c0c030f00c30330
noncomputable def c206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf1c33c4ccf1f33c7f0f10c3c730f13c3c40cf1
noncomputable def c206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c206tll c206tlr
noncomputable def c206trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc38300e3c03bf00e0033700cd3f3c7fcf1c00343032
noncomputable def c206trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff000cc0c3f030f00ce3cc3bf30e00338c003
noncomputable def c206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c206trl c206trr
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c206t⟩
theorem c206tll_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tll.values = true := by
  decide +kernel
theorem c206tlr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlr.values = true := by
  decide +kernel
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c206tll c206tlr (by decide +kernel) c206tll_closed c206tlr_closed
theorem c206trl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trl.values = true := by
  decide +kernel
theorem c206trr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trr.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c206trl c206trr (by decide +kernel) c206trl_closed c206trr_closed
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 14223757217
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3033c0f003033b0ce0c0cc3203370cd03c403030c0031c3c4c0e
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 14223821217
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f100c0c3000c43f1
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33b00300ff0ce30c8c0e0338cce
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 14223837217
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c33f0f003033b0ce0f0cc3203f70fd03c403030c0031c3c4c0e
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 20623757217
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f34c3cd30fc403f1c0fc403cd003c730f0c00c700f0000c000f00c3c300f1
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f300fc3f03c3c0ccf03cfc0f30ce3000f00ce0c03800ce0c3380f03
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 20623813217
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x156d5a5400056356950000000ca04aa40013ab82a900000a0400055a3281000b9ac6aa0002b6b1aa8000b1ac6aa000046ad1800000000060000036ad180000b9ab6aa0aab8019aa8
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1540cd62dd5750000ccf015556d62dc0550000403521c000267c05556358b72a90001dc58002c6ad50e000b9ab5438002800050e01540cd5b754828000382000adab5438aab8013556
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22819593121) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x320cd6b1ad5b500279ac6358b6b1cd5b1ab5b568000), (unpackWindows 5 3 5 0x1557015455200028000), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22819593121) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 20623837217
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ff4c3fd30fc403f1c0fc403fd003c730f0c00c700f0000c000f00c3c300f1
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f300fc3fc3c3f0ccfc3cff0f30ce3000f00ce0c03800ce0c3380fc3
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 24463733217
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34cf1f3c40f100c303000c70f1
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f0ce303bc0e033b003
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 24463813217
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04002b6bdcd8000bdcf7360aa40000281000bdcb6aa0aa4001dcd80000000060000036ad1800001dcb4600aad801dcd8
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b57b9ec556ec0003b1405b65b5ec5016c0ee7b1400067b96950001968ca0400065b569500015ee5a5405503b9da1
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89797249) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000403000bdcb5438aa400077162ab60075598002800050e522c0003b3405503b96ed520a0000e08002b6ad50e
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15b500008f701555ee62dc05567b98b72a90004ecec05565b58b72ab60046cac002b6b1b2b000bdcc6cac05503b98b7
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1410628323743) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24536391365) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b9eb6bd003b9ee6bdc83b9cb6bdcb5b568000), (unpackWindows 5 3 5 0x155b015455200028000), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89797249) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1410628323743) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24536391365) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
