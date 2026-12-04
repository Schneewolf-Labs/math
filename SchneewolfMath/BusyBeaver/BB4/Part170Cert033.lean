import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c2392M : Machine 4 := unpackMachine4 783453337
noncomputable def c2392tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e7a715b000bc69c56c2b271a468f00565234e4c00014e2b1700029e9cdb0000b1a736c0ac48007a14000000006000007158180015803d3890ac99e91a3c
noncomputable def c2392tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x158000120c056538a9e3000bc56183993780f48f264df48d23c8ac9c69c7a9624a0000e08000539bb950000000ca040002b032812b267a71ea4002800060e
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739942335105) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x234e1e9ce2b148d007a46913d234e280038000), (unpackWindows 5 3 5 0x1593015856240028000), c2392t⟩
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tl.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392tr.values = true := by
  decide +kernel
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 2) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739942335105) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 783461337
noncomputable def c2393tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17580f1a3c002f18d30b00029e9cdb0000b1a736c005600f4e240000000060000053181802b12001e85000b9e34c2c
noncomputable def c2393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x539bb952b120000a04000000328100018c0ca040564634e4c2b2678c68f0175c631a3c2b2718c68f00004698c5c
noncomputable def c2393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100292303420) c2393tll c2393tlr
noncomputable def c2393trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d31860e05d718d1fc58928000382000a000183817580f47f12b2718d1f8400b9e9c5ed002f1a717b41759e347f1
noncomputable def c2393trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1591a6278d937c6318d20158000120d9379e318d2bade03c634993780f18d2bade78c634aeb7c6318d2
noncomputable def c2393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3210353866962) c2393trl c2393trr
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741316184033) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8d387a7298c46988c6878d007a46313c6203c40038000), (unpackWindows 7 3 5 0x5cac980ac05d656240028000), c2393t⟩
theorem c2393tll_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tll.values = true := by
  decide +kernel
theorem c2393tlr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tlr.values = true := by
  decide +kernel
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100292303420) c2393tll c2393tlr (by decide +kernel) c2393tll_closed c2393tlr_closed
theorem c2393trl_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393trl.values = true := by
  decide +kernel
theorem c2393trr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393trr.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3210353866962) c2393trl c2393trr (by decide +kernel) c2393trl_closed c2393trr_closed
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 2) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741316184033) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 783469337
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x328100010c5e6554f69e18bd02a920000a05b448000281015403c3091eda00f0c2400000000600aa480078146d12001e0500029e18ba8
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13500f07e37cd403c1f8d4f99e1855e0154000120deda0000483000a00014394f68000a1e9a9e001db054928000382a24a0000e080099e1855e
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656373406133) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c3003c00038000), (unpackWindows 12 3 5 0x7b68a7cc009cd4f53daf9a813500aa6d1255240028000), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656373406133) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 783381357
noncomputable def c2395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf30df0c8c0e03c70f100c0ccc30c430d
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2395t⟩
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  decide +kernel
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 783397357
noncomputable def c2396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc0f3cc37c32303b0f13034c3100c0ccc03c430d
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2396t⟩
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  decide +kernel
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 783413357
noncomputable def c2397tllll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x64f699007451497000001401d289d3064f6990001d14970000001289d503000000000000000c00000000a452503000000005114940c00014c2400001d214
noncomputable def c2397tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x14c2914948190c64f6914a22a0646993da45288a8191a64f6874a22a06464f699451451497000053074a22a0643193da1d288a819000053114a22a064
noncomputable def c2397tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1818792649559396956) c2397tllll c2397tlllr
noncomputable def c2397tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x14c64f1d14a275a0c64f69289d520646993da4a27548191a64f694452520646993da29149481900005314452520643193da5114948190000531289d52064
noncomputable def c2397tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x3da64f45251149f000001514944527c14c64f45251149f053193d288a4527c14c64f4514a275a0f6993d145289d680000054a229149f0f6993d288a4527c
noncomputable def c2397tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1110581267191602536) c2397tllrl c2397tllrr
noncomputable def c2397tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 893109699852181604) c2397tlll c2397tllr
noncomputable def c2397tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x494452505400000227540c50100000088a452505400000000000c50114c64f89d51149f0f6993e27544527c005309000000140400000114940c501
noncomputable def c2397tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x531949445250f4014c6622914943d64f69988a45250f4000015149481f310000001d289d505400053000074a2250000054a22a07cc4000016275481f31
noncomputable def c2397tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 125914354709) c2397tlrll c2397tlrlr
noncomputable def c2397tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x64f6994525113d2593da65288a44f490053194525113d2593da6514a27543d00531975445250f593da65d5114943d00531945289d50f4014c65288a44f49
noncomputable def c2397tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x14c64f4a22a07da4c64f6914514a2656993da4514528994c64f6874514a26564f69989d5113d24c64f6801d14a2656993da0074528995a64f6874514a265
noncomputable def c2397tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5847625710718793) c2397tlrrl c2397tlrrr
noncomputable def c2397tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1818792697005380669) c2397tlrl c2397tlrr
noncomputable def c2397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1522385834620) c2397tll c2397tlr
noncomputable def c2397trlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x64f6991d14a229d593da6401d288a750053191d14a229d4f6993e275481f6914c64f4525207da4f6993d149481f6914c64f89d5207da4014c6401d288a75
noncomputable def c2397trllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x52914943038530914000000702000005000000303993da6474514978964f6994514a229d593da6400074978964f6990074525e2593da65145149789
noncomputable def c2397trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5847551889148533) c2397trlll c2397trllr
noncomputable def c2397trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x14c64f511494691853193ca45251a463da64f291494691853193d14a229a460000054a2754303853193c74a229a463da64f1d288a6918f6993d14a229a46
noncomputable def c2397trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x15f1d288a4608f6995c74514514a3da6574514514528f6995c00074514a14c64f4a27546918f6993d289d51a463da6570000074528f6995c01d14514a
noncomputable def c2397trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1110581323025947206) c2397trlrl c2397trlrr
noncomputable def c2397trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1461448936462) c2397trll c2397trlr
noncomputable def c2397trrll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x15f5114944608c64f7ca452511826993df2914944609a64f7d14a2291826993df1d288a460800057d14a2291823193df45288a460800057ca45251182
noncomputable def c2397trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x3193da1d14a264acc64f6801d28992b6993da0074a264ada64f7d289d511826993df511494460800057d289d511823193df4a27544608000530000000903
noncomputable def c2397trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 893111117191385474) c2397trrll c2397trrlr
noncomputable def c2397trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x6993da494452654c0005312511499533193da494452654cc64f6a2291499533193da4514a264ada64f6914528992b00014c88a452654da64f6a229149953
noncomputable def c2397trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x6993da45289d654c00053114a2759533193da45289d654cc64f6874a2759533193da754452654da64f69d5114995300014c1d289d654da64f6874a275953
noncomputable def c2397trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 91385379461459) c2397trrrl c2397trrrr
noncomputable def c2397trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1901916003498498347) c2397trrl c2397trrr
noncomputable def c2397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 893111061440532866) c2397trl c2397trr
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1110581315568672617) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 26 4 6 0x4514a21d14a20074a245289d1d289d4a27545114942914947544524944524514521d145288a4520074520001d289d5114525114514511d14510074514a22910001d145288a1d288a000007000000), (unpackWindows 10 4 6 0x6993da3193da64f6990053193da64f14c64f00014c005309000005000000), c2397t⟩
theorem c2397tllll_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tllll.values = true := by
  decide +kernel
theorem c2397tlllr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tlllr.values = true := by
  decide +kernel
theorem c2397tlll_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1818792649559396956) c2397tllll c2397tlllr (by decide +kernel) c2397tllll_closed c2397tlllr_closed
theorem c2397tllrl_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tllrl.values = true := by
  decide +kernel
theorem c2397tllrr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tllrr.values = true := by
  decide +kernel
theorem c2397tllr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1110581267191602536) c2397tllrl c2397tllrr (by decide +kernel) c2397tllrl_closed c2397tllrr_closed
theorem c2397tll_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 893109699852181604) c2397tlll c2397tllr (by decide +kernel) c2397tlll_closed c2397tllr_closed
theorem c2397tlrll_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tlrll.values = true := by
  decide +kernel
theorem c2397tlrlr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tlrlr.values = true := by
  decide +kernel
theorem c2397tlrl_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 125914354709) c2397tlrll c2397tlrlr (by decide +kernel) c2397tlrll_closed c2397tlrlr_closed
theorem c2397tlrrl_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tlrrl.values = true := by
  decide +kernel
theorem c2397tlrrr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tlrrr.values = true := by
  decide +kernel
theorem c2397tlrr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5847625710718793) c2397tlrrl c2397tlrrr (by decide +kernel) c2397tlrrl_closed c2397tlrrr_closed
theorem c2397tlr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1818792697005380669) c2397tlrl c2397tlrr (by decide +kernel) c2397tlrl_closed c2397tlrr_closed
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1522385834620) c2397tll c2397tlr (by decide +kernel) c2397tll_closed c2397tlr_closed
theorem c2397trlll_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397trlll.values = true := by
  decide +kernel
theorem c2397trllr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397trllr.values = true := by
  decide +kernel
theorem c2397trll_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5847551889148533) c2397trlll c2397trllr (by decide +kernel) c2397trlll_closed c2397trllr_closed
theorem c2397trlrl_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397trlrl.values = true := by
  decide +kernel
theorem c2397trlrr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397trlrr.values = true := by
  decide +kernel
theorem c2397trlr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1110581323025947206) c2397trlrl c2397trlrr (by decide +kernel) c2397trlrl_closed c2397trlrr_closed
theorem c2397trl_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1461448936462) c2397trll c2397trlr (by decide +kernel) c2397trll_closed c2397trlr_closed
theorem c2397trrll_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397trrll.values = true := by
  decide +kernel
theorem c2397trrlr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397trrlr.values = true := by
  decide +kernel
theorem c2397trrl_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 893111117191385474) c2397trrll c2397trrlr (by decide +kernel) c2397trrll_closed c2397trrlr_closed
theorem c2397trrrl_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397trrrl.values = true := by
  decide +kernel
theorem c2397trrrr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397trrrr.values = true := by
  decide +kernel
theorem c2397trrr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 91385379461459) c2397trrrl c2397trrrr (by decide +kernel) c2397trrrl_closed c2397trrrr_closed
theorem c2397trr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1901916003498498347) c2397trrl c2397trrr (by decide +kernel) c2397trrl_closed c2397trrr_closed
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 893111061440532866) c2397trl c2397trr (by decide +kernel) c2397trl_closed c2397trr_closed
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 3) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1110581315568672617) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 783429357
noncomputable def c2398tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x116b8a04aa480002810000000ca0400035ae281000116b5c500004a2d71400000000600aa480077140000d6b5c500003a51714
noncomputable def c2398tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000483000b16b5ae8002ca2d6ba000ae945ae80029dd28aa015403ba4954928000382000a0001438002b5ad6ba
noncomputable def c2398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77783681) c2398tl c2398tr
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3ba4e9440774a2d8b5ad6b40038000), (unpackWindows 4 3 5 0x15455240028000), c2398t⟩
theorem c2398tl_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tl.values = true := by
  decide +kernel
theorem c2398tr_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398tr.values = true := by
  decide +kernel
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77783681) c2398tl c2398tr (by decide +kernel) c2398tl_closed c2398tr_closed
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 783461357
noncomputable def c2399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef03bf3dccf4f3df0cbcf1c3c4cf130c40303333ccc03c433d
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2399t⟩
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  decide +kernel
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 783477357
noncomputable def c2400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d03c70f1f0f4c3100c0cccf333c31
noncomputable def c2400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccc0e3cf7f3df0cb033
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2400t⟩
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tl.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tr.values = true := by
  decide +kernel
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 783509357
noncomputable def c2401tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x116b8a04aa480002810000000ca0400035ae281000116b5c500004e2d71400000000600aa480077140000d6b5c500003a71714
noncomputable def c2401tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000483000b16b5ae8002ce2d6ba000ae9c5ae80029dd38aa015403ba6954928000382000a0001438002b5ad6ba
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81977985) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3ba6e9c40774e2d8b5ad6b40038000), (unpackWindows 4 3 5 0x15455240028000), c2401t⟩
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401tl.values = true := by
  decide +kernel
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401tr.values = true := by
  decide +kernel
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 2) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81977985) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 783373377
noncomputable def c2402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30370f133c7cf1f330c3100c303033300f1
noncomputable def c2402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3fc3b03303cf30e303bc0e0c38f0e
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2402t⟩
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tl.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tr.values = true := by
  decide +kernel
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 783397377
noncomputable def c2403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc0f3303830ecc3b0f13034c3100c0ccc03c7c32
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2403t⟩
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  decide +kernel
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 783429377
noncomputable def c2404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf300cf0330c3b00e303b30ef0cb0f13034c3100c0ccc03c400e
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2404t⟩
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  decide +kernel
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 783453377
noncomputable def c2405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3cc3b0333038cfdf0c830ec3c4c3103c7c0c00c3c303330c3d
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2405t⟩
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 1) c2405t.values = true := by
  decide +kernel
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 783461377
noncomputable def c2406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40f1c3c4c3100c0cccf333c31
noncomputable def c2406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303ccf0e303830ecc3bf0e
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2406t⟩
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tl.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tr.values = true := by
  decide +kernel
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 783469377
noncomputable def c2407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cc0f3303830ecc3b0f130f4c3100c0ccc03c7c32
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2407t⟩
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 1) c2407t.values = true := by
  decide +kernel
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 783477377
noncomputable def c2408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c70f130f4c3100c0cccf333c31
noncomputable def c2408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303cff0e0c3b30e3c3b033
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2408t⟩
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tl.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tr.values = true := by
  decide +kernel
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 2063365397
noncomputable def c2409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30f333bc32303b0330fc40f1c3c4ccc00c00f030c73f1
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2409t⟩
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 1) c2409t.values = true := by
  decide +kernel
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 3343365397
noncomputable def c2410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cc0ec0cc30f03c70f100c0ccc30c7c32
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2410t⟩
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 1) c2410t.values = true := by
  decide +kernel
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 4623365397
noncomputable def c2411tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330310c33330cc0c0c4c3f0000c003f0c0fc3c3f0
noncomputable def c2411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc4cff1c03c40ff1c3fc7cff1
noncomputable def c2411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2411tll c2411tlr
noncomputable def c2411trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3833ceccf3b000e3c0c800f2c03c8300e
noncomputable def c2411trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033fc30f3033f030f000ccc03300c3cc30f
noncomputable def c2411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c2411trl c2411trr
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2411t⟩
theorem c2411tll_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tll.values = true := by
  decide +kernel
theorem c2411tlr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tlr.values = true := by
  decide +kernel
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2411tll c2411tlr (by decide +kernel) c2411tll_closed c2411tlr_closed
theorem c2411trl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trl.values = true := by
  decide +kernel
theorem c2411trr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trr.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c2411trl c2411trr (by decide +kernel) c2411trl_closed c2411trr_closed
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 11023365397
noncomputable def c2412tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x5e06eca63a9d052890000050100026a9a99170000992ca645c5e06e6a63a9d0000049054c1400000c495305052890001cc140000000000c0000009121c3005ce2400073051781f3126645c
noncomputable def c2412tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xa64487020001400002839781bb2991d492891400001c08e245000007020002524155cc4000931255731000000003140400004870c5015e07c00075cc5781b9a991d49
noncomputable def c2412tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408507224425729) c2412tll c2412tlr
noncomputable def c2412trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x206dd92ca6392005280000240c02578ea9a9820095d992ca60a06ddaa6a639281f5c731264e802579124205681f5c0000387800059124152a00014731254a802571cc4a056
noncomputable def c2412trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x95e0a63aa66f257812664b1fc0000b29912272578299126d0c95e000731f4b0052801cc489df5ce0073122700001054c240c0000495309030052a9912407c00009a991227
noncomputable def c2412tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 551740088781059) c2412trl c2412trr
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23909747214) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 6 0x664b298ea92ca6a9a98ea9aca649a9912664b298e6a6331264c4954905699121cc4a44900073244870001c0000), (unpackWindows 12 3 6 0x25781781f5e06e07d70095df5ce00529738914a240009000140000), c2412t⟩
theorem c2412tll_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tll.values = true := by
  decide +kernel
theorem c2412tlr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tlr.values = true := by
  decide +kernel
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408507224425729) c2412tll c2412tlr (by decide +kernel) c2412tll_closed c2412tlr_closed
theorem c2412trl_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trl.values = true := by
  decide +kernel
theorem c2412trr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412trr.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 551740088781059) c2412trl c2412trr (by decide +kernel) c2412trl_closed c2412trr_closed
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 2) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23909747214) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 12303365397
noncomputable def c2413tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa48000281001396b5d70004bb2d75c0012d765d700049dad75c00000000600aa48007714016603b5d70004b5ad75c
noncomputable def c2413tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb3b80076ba0012ecbaf454928000382000a0001438004b5aebd10012d752f0405980eebd1001276baf44004e5aebd1
noncomputable def c2413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2413tll c2413tlr
noncomputable def c2413trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000483026e76bb34809bb5aecd2026f96bb34809bbb2d6ba026e76b5ae809bb5ad6ba026f96b5ae809bb5d96ba
noncomputable def c2413trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29daea4f000196ba89c0003b2ea27000a77526ac05500eea270000d75120c00065d44830000d75205c00035aea27
noncomputable def c2413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61408387) c2413trl c2413trr
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41742685882) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1aecb5d4765d96b9ad71dae01dcecb72d6b5ad3b5a03b40038000), (unpackWindows 6 3 5 0x5980aa2a9200240028000), c2413t⟩
theorem c2413tll_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tll.values = true := by
  decide +kernel
theorem c2413tlr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tlr.values = true := by
  decide +kernel
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2413tll c2413tlr (by decide +kernel) c2413tll_closed c2413tlr_closed
theorem c2413trl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trl.values = true := by
  decide +kernel
theorem c2413trr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trr.values = true := by
  decide +kernel
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61408387) c2413trl c2413trr (by decide +kernel) c2413trl_closed c2413trr_closed
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41742685882) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 16143365397
noncomputable def c2414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cff033303bc0e0cffcf1c3c4cf130c40303333ccc03c7c32
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2414t⟩
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  decide +kernel
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 17423365397
noncomputable def c2415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c73cc3f33fcc3333ccc00c00ccc3303cc
noncomputable def c2415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf230cbc3233c8ff1c3c4cf1f3c7ff1
noncomputable def c2415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2415tll c2415tlr
noncomputable def c2415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333f3bfcec0cccceffc8c0ef03bcce
noncomputable def c2415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3cfff3fc3fc33f3ccff33c0ff33f
noncomputable def c2415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2415trl c2415trr
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2415t⟩
theorem c2415tll_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tll.values = true := by
  decide +kernel
theorem c2415tlr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tlr.values = true := by
  decide +kernel
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2415tll c2415tlr (by decide +kernel) c2415tll_closed c2415tlr_closed
theorem c2415trl_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415trl.values = true := by
  decide +kernel
theorem c2415trr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415trr.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2415trl c2415trr (by decide +kernel) c2415trl_closed c2415trr_closed
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 23823365397
noncomputable def c2416tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a920000a04004bb3573400137cd5cd00005e75714000000006000003ae71802a92001dc500003af5714
noncomputable def c2416tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaebceaa8002800050e000aeb9d43949280003820001738ca04004de756b90012ebd5ae400055d7382
noncomputable def c2416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2416tll c2416tlr
noncomputable def c2416trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13ab920c096d5d78560154000120c096baf3856025a7766b08096d5d9ac2025aebe6b080969dd7856
noncomputable def c2416trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4b619abb37d2d855d7ccf4b6003bb37c00066aeba70154775e67c05555d799f015403bae9d2d81dd7ccf
noncomputable def c2416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99280003) c2416trl c2416trr
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702380714) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xebe6aec9dd9abae775ef9abb3575eb79d5d79e6ae01dceb9c0038000), (unpackWindows 6 3 5 0x9680aa2a9200240028000), c2416t⟩
theorem c2416tll_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tll.values = true := by
  decide +kernel
theorem c2416tlr_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tlr.values = true := by
  decide +kernel
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2416tll c2416tlr (by decide +kernel) c2416tll_closed c2416tlr_closed
theorem c2416trl_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416trl.values = true := by
  decide +kernel
theorem c2416trr_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416trr.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99280003) c2416trl c2416trr (by decide +kernel) c2416trl_closed c2416trr_closed
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 2) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702380714) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 783413437
noncomputable def c2417tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf03f3c330f00fcc33f303c3c03330cccc3f030000c3303000cc00f30
noncomputable def c2417tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fccc3f00f3c0ccf3333c33cf0f03c330f33ff0ccfc03ff0300f0c33c
noncomputable def c2417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c2417tll c2417tlr
noncomputable def c2417trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cd0cf34cccd3c3340ccdcf3373f0d30337300d003c40cf1ccc3730cd
noncomputable def c2417trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fcccff3300ccc0f3333cc300e0cc3b3fcd03f34cfcd3c0c83f0e
noncomputable def c2417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c2417trl c2417trr
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0xfcc3300), c2417t⟩
theorem c2417tll_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tll.values = true := by
  decide +kernel
theorem c2417tlr_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tlr.values = true := by
  decide +kernel
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c2417tll c2417tlr (by decide +kernel) c2417tll_closed c2417tlr_closed
theorem c2417trl_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417trl.values = true := by
  decide +kernel
theorem c2417trr_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417trr.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c2417trl c2417trr (by decide +kernel) c2417trl_closed c2417trr_closed
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 783429437
noncomputable def c2418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f1c3c4c0d33f3cfc00c3c30f0f0c31
noncomputable def c2418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cff0e00cf0330c3b30e003b00e3038f0e
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2418t⟩
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tl.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tr.values = true := by
  decide +kernel
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 783493437
noncomputable def c2419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc00c3c30f0f3cfc
noncomputable def c2419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc323038cfd30c40f1c3c7cfd
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2419t⟩
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tl.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tr.values = true := by
  decide +kernel
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 783413537
noncomputable def c2420tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca040562aeabcc0158fbaaf30ac48000281015803bee90002dd57ab0000000006000005eb01802b12001de500029df7ab0
noncomputable def c2420tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158fbd670c002deb060e0158000120c0562af59c32b2677dd55589280003820000abd60540003ef58152b27755d554002800060e
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90190465) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xefbdd577deaabd6f5800ef7dd4aba80038000), (unpackWindows 4 3 5 0x15856240028000), c2420t⟩
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tl.values = true := by
  decide +kernel
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tr.values = true := by
  decide +kernel
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90190465) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 783453557
noncomputable def c2421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3fdf0c8c0e03c70f100c0cfc30c43fd
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2421t⟩
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  decide +kernel
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 783461557
noncomputable def c2422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40f1c3c4c3100c0cfcf3f3c31
noncomputable def c2422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc323038ffdf3f43fdcff7ffd
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2422t⟩
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tl.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422tr.values = true := by
  decide +kernel
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 1) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 4623365577
noncomputable def c2423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033033f3ce30383ce00cf0f1f0c8c3100c0cfc03c400e
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2423t⟩
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  decide +kernel
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 5903365577
noncomputable def c2424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0330f3b3cec0cf0f1f0c8c3100c0cfc03c4c0e
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2424t⟩
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  decide +kernel
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 9743365577
noncomputable def c2425tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff33ffcccff00ffc33ff003fc30ff030fc000c00ff0cc3f033fc
noncomputable def c2425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c830f2cfcc400f103fc40f3133cc4333100cc4c331cccc43f31
noncomputable def c2425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c2425tll c2425tlr
noncomputable def c2425trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3833ce3ffc8300e00f380ff20ffcb33f23c3c833f23cfcb3ff2
noncomputable def c2425trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f3ccfcfc0f3cc3cf03f3f00cf3033cc03333f383fce0033c03cf
noncomputable def c2425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c2425trl c2425trr
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2425t⟩
theorem c2425tll_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tll.values = true := by
  decide +kernel
theorem c2425tlr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tlr.values = true := by
  decide +kernel
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c2425tll c2425tlr (by decide +kernel) c2425tll_closed c2425tlr_closed
theorem c2425trl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425trl.values = true := by
  decide +kernel
theorem c2425trr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425trr.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c2425trl c2425trr (by decide +kernel) c2425trl_closed c2425trr_closed
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 12303365577
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef038cf1f3c7c3230c40f100c0cfcf3f30f1
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf33fccc0cfc0cc333cf38fceff3b333
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 17423365577
noncomputable def c2427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303303fcc0e0f3b3ce03c70f100c0cfc30c7c32
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2427t⟩
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  decide +kernel
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 18703365577
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03c70f1f0c8c3100c0cfcf3f3c31
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03ff033cf38fceff3bc33
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 1) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 22543365577
noncomputable def c2429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1f3c43f1cfc40f1c3c7cfc00c0cfc30c4cf1
noncomputable def c2429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffff3b033c0fc3cecf38cce303bc0ef338fce
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2429t⟩
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tl.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429tr.values = true := by
  decide +kernel
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 1) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 4623365597
noncomputable def c2430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100cb3f1c3c43f13fc7cfc30c70f000c00f033f00f1
noncomputable def c2430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc03c3cfcf3fccec0cf0ce30380ce333800f
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2430t⟩
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tl.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430tr.values = true := by
  decide +kernel
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 1) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 5903365597
noncomputable def c2431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00f00cf033033f0f1f0c8c3100c0cfc03c4c0e
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2431t⟩
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 1) c2431t.values = true := by
  decide +kernel
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
