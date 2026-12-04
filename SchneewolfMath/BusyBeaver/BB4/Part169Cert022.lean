import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c975M : Machine 4 := unpackMachine4 395437437
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f000f1ccfc330f0cf3c33ff00fcc03330cccc00c30000c33030cf0c33f30
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33030fc0c3c0e33cc8300e00c0cc032330c8c3cd03334cccd33f34c332
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 395437497
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cc0320c03800f1000c33030030f0c0cd
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 395437537
noncomputable def c977tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x533601ce740002ce98ba82ab74c5e7014cd80039d000014c3c6000000e9879400000000600aa38000180000178206000004e98794
noncomputable def c977tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa60073a6d0001878ca0400053178150154000e8740000003281533739ce7414cdde739d053378bce7400004103281
noncomputable def c977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1429568174544) c977tll c977tlr
noncomputable def c977trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550e9863e000b7821438002d30f50e01558bc368805500003822a9939ce9b4aa65e73a6d01558bce9b4002800050e
noncomputable def c977trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x554e74c33000a01d30ac002de74c2b015439d30ccaa65e74de22a9801d3788aa60e74de22a9939d378800062f0403
noncomputable def c977tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22899426878) c977trl c977trr
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731770206829) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x4e981d314c5ef3a4e741ce801d3179de739ce639cc039e2f0a61f78200018000), (unpackWindows 4 3 5 0x2a9802a80028000), c977t⟩
theorem c977tll_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tll.values = true := by
  decide +kernel
theorem c977tlr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tlr.values = true := by
  decide +kernel
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1429568174544) c977tll c977tlr (by decide +kernel) c977tll_closed c977tlr_closed
theorem c977trl_closed : every (GhostNGram.checkLocal c977M c977S 2) c977trl.values = true := by
  decide +kernel
theorem c977trr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977trr.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22899426878) c977trl c977trr (by decide +kernel) c977trl_closed c977trr_closed
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 2) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731770206829) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 395437557
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3c003c73cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0ccf320c0383c0e300c8cc3233334c3cd33f34c332
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 2) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 395437577
noncomputable def c979tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c330f0cccc03f30cfcc03c30cf0c33030000c03030030c03330
noncomputable def c979tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd303340c3c0f0f000f10ffc33ff0cf3c033f0ccfc0303c
noncomputable def c979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c979tll c979tlr
noncomputable def c979trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33230cc8c032030c8cc3203f34cfcd3333403cd30f340032
noncomputable def c979trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf030fc0c00ce00c0c33030c0380c0e33cc800f2000383c0e
noncomputable def c979tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c979trl c979trr
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c979t⟩
theorem c979tll_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tll.values = true := by
  decide +kernel
theorem c979tlr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tlr.values = true := by
  decide +kernel
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c979tll c979tlr (by decide +kernel) c979tll_closed c979tlr_closed
theorem c979trl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979trl.values = true := by
  decide +kernel
theorem c979trr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979trr.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c979trl c979trr (by decide +kernel) c979trl_closed c979trr_closed
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 1739437217
noncomputable def c980tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36a700718c85572000e32375c80038c8529c01c632005c8e568b000000000600aa38000180528e00006014ac80038c8
noncomputable def c980tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37b70e318c8da9c38c63201b70e318c856dc38c632375c80718c856dc01c63237b700718c8557201c63214a70e318c8
noncomputable def c980tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117843630280) c980tllll c980tlllr
noncomputable def c980tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b50e56aa9da94000e4754a50e56aa9da94395aaa4055000391d0000000ca040005988281000039598554a5000391d
noncomputable def c980tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5295195aaa55bd8e56aa9def6395aaa76ad8e56aa9ded4395aaa400d8e56aa952b6395aaa41bd8e56aa9
noncomputable def c980tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491710864041) c980tllrl c980tllrr
noncomputable def c980tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1957501128) c980tlll c980tllr
noncomputable def c980tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37bdc656aa9dab7195aaa41bdc656aa956f7195aaa400dc656aa906d5195aaa55b54656aa9ded5195aaa54adc656aa9
noncomputable def c980tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6f638c76e54ad8e31db9dab638c76e77b50e31db9da9438c76e41b50e31db956d438c76e400d8e31db9
noncomputable def c980tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418696269241) c980tlrll c980tlrlr
noncomputable def c980tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36adc631db9ded518c76e400dc631db952b718c76e41b54631db9def638c76e54a54631db9da9518c76e55b54631db9
noncomputable def c980tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6ea01c65954aa8071965daaa01c65954a5007196556f718c76e77bdc631db9000168c76e76a50071965
noncomputable def c980tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 119661600185) c980tlrrl c980tlrrr
noncomputable def c980tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1493992414649) c980tlrl c980tlrr
noncomputable def c980tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3755217349289) c980tll c980tlr
noncomputable def c980trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14a50000382deea38c6594002cad196501540000e081ba8e31965deea01c65954aa8e31965daaa38c65955ba8e31965
noncomputable def c980trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14ad8071546ded4000d5195b50071546ded401c551b6a500035465294000143b6a5000050e000b2b332895b50003546
noncomputable def c980trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c980trlll c980trllr
noncomputable def c980trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xdcad154606f638c55195bd8e31546def638c55194ad8e3154606f601c55195bd8071546def601c551b6ad8e31546
noncomputable def c980trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdaaa38cb36b7ba8072cda52aa38cb3681ba8072cdada9401cb3694aa8072cdadaaa01cb3695ba8072cda
noncomputable def c980trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117321327942) c980trlrl c980trlrr
noncomputable def c980trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757425759558) c980trll c980trlr
noncomputable def c980trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15b50072b2b529401cacaf6a50072b2b06d401cacac0005a3271756ea38cb36b7ba8e32cda00012b3100c0028072b2b
noncomputable def c980trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6d438c9d5d4a50e32757da9438c9d5d5b50e32b2b529438cacaf6a50e32b2b06d438cacaf7b50e32b2b
noncomputable def c980trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3828158507819) c980trrll c980trrlr
noncomputable def c980trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36a5463275756f638c9d5f7bd8e32757529518c9d5f6ad8e32757ded438c9d5c00d8e3275752b638c9d5c1bd8e32757
noncomputable def c980trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef718c9d5c1bdc63275756f718c9d5d4adc63275756d518c9d5f7b54632757003718c9d5f6adc632757
noncomputable def c980trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117379901271) c980trrrl c980trrrr
noncomputable def c980trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491710715735) c980trrl c980trrr
noncomputable def c980tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 118797577434) c980trl c980trr
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1493172689253) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xe561c6401ca5688e3100e32b300018000), (unpackWindows 19 3 5 0x1bded5bd837bdab6a56c00def7556ea0dd76aaa955ded4ada81b56d4a529402a80028000), c980t⟩
theorem c980tllll_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tllll.values = true := by
  decide +kernel
theorem c980tlllr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlllr.values = true := by
  decide +kernel
theorem c980tlll_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117843630280) c980tllll c980tlllr (by decide +kernel) c980tllll_closed c980tlllr_closed
theorem c980tllrl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tllrl.values = true := by
  decide +kernel
theorem c980tllrr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tllrr.values = true := by
  decide +kernel
theorem c980tllr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491710864041) c980tllrl c980tllrr (by decide +kernel) c980tllrl_closed c980tllrr_closed
theorem c980tll_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1957501128) c980tlll c980tllr (by decide +kernel) c980tlll_closed c980tllr_closed
theorem c980tlrll_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlrll.values = true := by
  decide +kernel
theorem c980tlrlr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlrlr.values = true := by
  decide +kernel
theorem c980tlrl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418696269241) c980tlrll c980tlrlr (by decide +kernel) c980tlrll_closed c980tlrlr_closed
theorem c980tlrrl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlrrl.values = true := by
  decide +kernel
theorem c980tlrrr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlrrr.values = true := by
  decide +kernel
theorem c980tlrr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 119661600185) c980tlrrl c980tlrrr (by decide +kernel) c980tlrrl_closed c980tlrrr_closed
theorem c980tlr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1493992414649) c980tlrl c980tlrr (by decide +kernel) c980tlrl_closed c980tlrr_closed
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3755217349289) c980tll c980tlr (by decide +kernel) c980tll_closed c980tlr_closed
theorem c980trlll_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trlll.values = true := by
  decide +kernel
theorem c980trllr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trllr.values = true := by
  decide +kernel
theorem c980trll_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c980trlll c980trllr (by decide +kernel) c980trlll_closed c980trllr_closed
theorem c980trlrl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trlrl.values = true := by
  decide +kernel
theorem c980trlrr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trlrr.values = true := by
  decide +kernel
theorem c980trlr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117321327942) c980trlrl c980trlrr (by decide +kernel) c980trlrl_closed c980trlrr_closed
theorem c980trl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757425759558) c980trll c980trlr (by decide +kernel) c980trll_closed c980trlr_closed
theorem c980trrll_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trrll.values = true := by
  decide +kernel
theorem c980trrlr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trrlr.values = true := by
  decide +kernel
theorem c980trrl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3828158507819) c980trrll c980trrlr (by decide +kernel) c980trrll_closed c980trrlr_closed
theorem c980trrrl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trrrl.values = true := by
  decide +kernel
theorem c980trrrr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trrrr.values = true := by
  decide +kernel
theorem c980trrr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117379901271) c980trrrl c980trrrr (by decide +kernel) c980trrrl_closed c980trrrr_closed
theorem c980trr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491710715735) c980trrl c980trrr (by decide +kernel) c980trrl_closed c980trrr_closed
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 118797577434) c980trl c980trr (by decide +kernel) c980trl_closed c980trr_closed
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1493172689253) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 3019437217
noncomputable def c981tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9ab318c63426ac80718d09ab238c634005cc6968b000000000600aa3800018001723a5a2c26ac80038d0
noncomputable def c981tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74d438c699400752d19d174d401c69940550003a1d00016620a04000599a28100003a59854007469664d
noncomputable def c981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c981tll c981tlr
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x14b334ec0e98e34b2b03a718d2cac0005a34717000b4b333a800052cc403000a01d2cadd350e34cda03a71a59519d350074cda000b4b33288002d2d1a6501540000e08002800050e03a63a59519d354634cda
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007165508197) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8d2c3a5a31a0e3400e94b463188e3100e34b300018000), (unpackWindows 6 3 5 0xe9800e74d402a80028000), c981t⟩
theorem c981tll_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tll.values = true := by
  decide +kernel
theorem c981tlr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlr.values = true := by
  decide +kernel
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c981tll c981tlr (by decide +kernel) c981tll_closed c981tlr_closed
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 2) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007165508197) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 8139437217
noncomputable def c982tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc0fc30cccc00c30000c330303c0c33c30
noncomputable def c982tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30340031003c733f03fcc330f0cf3c33ff0
noncomputable def c982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c982tll c982tlr
noncomputable def c982trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c8c0320c0c8c3cd0c334cccd0f334cfcd
noncomputable def c982trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c33030fc0c3c0e30cc8cf320c0380003
noncomputable def c982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c982trl c982trr
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c982t⟩
theorem c982tll_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tll.values = true := by
  decide +kernel
theorem c982tlr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tlr.values = true := by
  decide +kernel
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c982tll c982tlr (by decide +kernel) c982tll_closed c982tlr_closed
theorem c982trl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982trl.values = true := by
  decide +kernel
theorem c982trr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982trr.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c982trl c982trr (by decide +kernel) c982trl_closed c982trr_closed
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 2) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 9419437217
noncomputable def c983tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f03c3c0f330cfcc0ff30cf0c0fc30000c330303c0c33330
noncomputable def c983tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303340c31003c40c0dcffc0fff03f3c333f03cfc00031
noncomputable def c983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c983tll c983tlr
noncomputable def c983trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c8c0320c0c8cc320cf34cfcd333343ccd30f343fcd
noncomputable def c983trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c33030fc0c030f0c0383c0e0ccc8cf320fcc80003
noncomputable def c983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c983trl c983trr
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c983t⟩
theorem c983tll_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tll.values = true := by
  decide +kernel
theorem c983tlr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tlr.values = true := by
  decide +kernel
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c983tll c983tlr (by decide +kernel) c983tll_closed c983tlr_closed
theorem c983trl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trl.values = true := by
  decide +kernel
theorem c983trr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trr.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c983trl c983trr (by decide +kernel) c983trl_closed c983trr_closed
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 2) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 10699437217
noncomputable def c984tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc330f03ccc03f30cfcc0fc300ccc0f030000c33030cf0c33330
noncomputable def c984tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0d303340031030c400f13cfc33ff0cf3c0fcf0ccfc0fff0
noncomputable def c984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c984tll c984tlr
noncomputable def c984trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c83c32300c83032030c833cd33f343ccd03334cccd30f343fcd
noncomputable def c984trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c03030cc0c3f030c0383c0e0ccc8cf320fcc80003
noncomputable def c984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c984trl c984trr
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c984t⟩
theorem c984tll_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tll.values = true := by
  decide +kernel
theorem c984tlr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tlr.values = true := by
  decide +kernel
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c984tll c984tlr (by decide +kernel) c984tll_closed c984tlr_closed
theorem c984trl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trl.values = true := by
  decide +kernel
theorem c984trr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984trr.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c984trl c984trr (by decide +kernel) c984trl_closed c984trr_closed
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 11979437217
noncomputable def c985tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc333303ccc33c30000c330303c0c0fc30
noncomputable def c985tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033400f1030373ff0cc3c33cf0ccfc00031
noncomputable def c985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65328) c985tll c985tlr
noncomputable def c985trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c83032330c8cfcd333343ccd30f34c032
noncomputable def c985trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c33030fc0c000333cc8300e0f0380c03
noncomputable def c985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c985trl c985trr
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c985t⟩
theorem c985tll_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tll.values = true := by
  decide +kernel
theorem c985tlr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tlr.values = true := by
  decide +kernel
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65328) c985tll c985tlr (by decide +kernel) c985tll_closed c985tlr_closed
theorem c985trl_closed : every (GhostNGram.checkLocal c985M c985S 2) c985trl.values = true := by
  decide +kernel
theorem c985trr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985trr.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c985trl c985trr (by decide +kernel) c985trl_closed c985trr_closed
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 2) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 14539437217
noncomputable def c986tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c0f0f0cfcc0ff300c3c0fc30cccc0f030000c33030cf0c0f330
noncomputable def c986tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40c0d3ffc00031030c4f3f00ffc033f0cf3c0fcf0ccfc33ff0
noncomputable def c986tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c986tll c986tlr
noncomputable def c986trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c8cc3233f343fcd300c8c3cd0cf343ccd0c334cccd00f340fcd
noncomputable def c986trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0cc0c0f030fc0c300e0f038cf3230cc833320fcc80003
noncomputable def c986tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c986trl c986trr
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c986t⟩
theorem c986tll_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tll.values = true := by
  decide +kernel
theorem c986tlr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tlr.values = true := by
  decide +kernel
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c986tll c986tlr (by decide +kernel) c986tll_closed c986tlr_closed
theorem c986trl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986trl.values = true := by
  decide +kernel
theorem c986trr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986trr.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c986trl c986trr (by decide +kernel) c986trl_closed c986trr_closed
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 2) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 15819437217
noncomputable def c987tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26ad80718d0ecf601c6343b3d80038d055f6000e34277d80038d001763a622c005dc6988b000000000600aa38000180528e00006026ad80038d0
noncomputable def c987tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14a50e98ba99a943a62ea40550003a1d5294000e8766a50003a1d0000000ca040006188281ecf638c63426adc6318d0ecf718c63400000e98615
noncomputable def c987tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2657928550608) c987tllll c987tlllr
noncomputable def c987tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15de8e989b19f7a3a626c66ae8e989b17cfa3a626c41de8e989b1ebe63a62ea400e8e989b103e63a62ea54f98e98ba99be63a62ea54ae8e989b1
noncomputable def c987tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x529f1a619367dec6989b1ef7b1a626c4007c69864d7cfb1a626c41dec6989b1003b1a626c54aec6989b19abb1a626c55dec6989b1
noncomputable def c987tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114191321521) c987tllrl c987tllrr
noncomputable def c987tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2144546163625) c987tlll c987tllr
noncomputable def c987tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15d780719d19f5e01c67466a780719d17cde01c67441d780719d19f5f1a61937bd7c69864d7cdf1a619341d7c69864d575f1a619354a780719d1
noncomputable def c987tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f350071a6d076601c69b67d7c6319d1ef5f18c6744007d3119d1ef5e38c67441d7c6319d1075e38c67455d78e319d19f5e38c67455d7c6319d1
noncomputable def c987tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112297433553) c987tlrll c987tlrlr
noncomputable def c987tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3bd98e31a6d7cd518c69b41d98e31a6d576638c69b67d98e31a6d9aae01c69b5f3b8071a6d9f6601c69b7bd98071a6d52ae01c69b5f350e31a6d
noncomputable def c987tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a94000143a6a50000382000a00014394a5000050e000b4c469b40550000382576718c69b67d9c631a6def6718c69b54a50000382
noncomputable def c987tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 127177792109) c987tlrrl c987tlrrr
noncomputable def c987tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1501494188653) c987tlrl c987tlrr
noncomputable def c987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656377079373) c987tll c987tlr
noncomputable def c987trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f350071546ebe601c551baf98003546529401c551a6a500715467cd4000d5194f98003546000b4c336894a500035469a94000d51a6f98003546
noncomputable def c987trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f350074de2076601d378baf9c63154603e63a615180f9c698546529518c551a6a546315469a9438c5519f350e31546ebe638c5519f354631546
noncomputable def c987trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1418696267078) c987trlll c987trllr
noncomputable def c987trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3bd98e34de27cd518d37881d98e34de2576638d378a7d98e34de29aae01d3789f3b8074de29f6601d378bbd98074de252ae01d3789f350e34de2
noncomputable def c987trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e638d30ad4a50074c2b9a9401d30adf350074c2b00014c3100c0006234797576718d378a7d9c634de2ef6718d37880028074c2b
noncomputable def c987trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 127177805282) c987trlrl c987trlrr
noncomputable def c987trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1501494201826) c987trll c987trlr
noncomputable def c987trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f35530cebf03e74c33afc000530cebf52954c33afe6a5530cebf53e718d30ae6f9c634c2b9be638d30afaf98e34c2b03e718d30afaf9c634c2b
noncomputable def c987trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef7b4c33afc1ded30cebf577b4c33afe7ded30cebf52bb4c33afe6aed30cebf9be74c33affaf9d30cebf003b4c33afdf3ed30cebf
noncomputable def c987trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1441451265727) c987trrll c987trrlr
noncomputable def c987trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26aec6347cf7cfb18d1f3fbde8e347cf003b18d1f3d4aec6347cf077a38d1f3d5de8e347cf52ba38d1f3e6ae8e347cf7cfa38d1f3e7de8e347cf
noncomputable def c987trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xebe638d1f7c0f98e347df53e638d1f7e6f98e347df529438d1f7e6a50e347df577b18d1f3e7dec6347cfef7b18d1f3df350e347df
noncomputable def c987trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 128519981007) c987trrrl c987trrrr
noncomputable def c987trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3907209167) c987trrl c987trrr
noncomputable def c987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1441379077163) c987trl c987trr
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2144530859278) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8d303a6231a0e3400e94c463188e3100e34c300018000), (unpackWindows 33 3 5 0x77bd9f7aaef41debe7d9abaa57400ebe779aaea55fbd9cfb357660ecfaf9cdf353e607cfbd7cfaf575e0ebdf37cd4f529e003df354d4a529402a80028000), c987t⟩
theorem c987tllll_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tllll.values = true := by
  decide +kernel
theorem c987tlllr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlllr.values = true := by
  decide +kernel
theorem c987tlll_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2657928550608) c987tllll c987tlllr (by decide +kernel) c987tllll_closed c987tlllr_closed
theorem c987tllrl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tllrl.values = true := by
  decide +kernel
theorem c987tllrr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tllrr.values = true := by
  decide +kernel
theorem c987tllr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114191321521) c987tllrl c987tllrr (by decide +kernel) c987tllrl_closed c987tllrr_closed
theorem c987tll_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2144546163625) c987tlll c987tllr (by decide +kernel) c987tlll_closed c987tllr_closed
theorem c987tlrll_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlrll.values = true := by
  decide +kernel
theorem c987tlrlr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlrlr.values = true := by
  decide +kernel
theorem c987tlrl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112297433553) c987tlrll c987tlrlr (by decide +kernel) c987tlrll_closed c987tlrlr_closed
theorem c987tlrrl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlrrl.values = true := by
  decide +kernel
theorem c987tlrrr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlrrr.values = true := by
  decide +kernel
theorem c987tlrr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 127177792109) c987tlrrl c987tlrrr (by decide +kernel) c987tlrrl_closed c987tlrrr_closed
theorem c987tlr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1501494188653) c987tlrl c987tlrr (by decide +kernel) c987tlrl_closed c987tlrr_closed
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656377079373) c987tll c987tlr (by decide +kernel) c987tll_closed c987tlr_closed
theorem c987trlll_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trlll.values = true := by
  decide +kernel
theorem c987trllr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trllr.values = true := by
  decide +kernel
theorem c987trll_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1418696267078) c987trlll c987trllr (by decide +kernel) c987trlll_closed c987trllr_closed
theorem c987trlrl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trlrl.values = true := by
  decide +kernel
theorem c987trlrr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trlrr.values = true := by
  decide +kernel
theorem c987trlr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 127177805282) c987trlrl c987trlrr (by decide +kernel) c987trlrl_closed c987trlrr_closed
theorem c987trl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1501494201826) c987trll c987trlr (by decide +kernel) c987trll_closed c987trlr_closed
theorem c987trrll_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trrll.values = true := by
  decide +kernel
theorem c987trrlr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trrlr.values = true := by
  decide +kernel
theorem c987trrl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1441451265727) c987trrll c987trrlr (by decide +kernel) c987trrll_closed c987trrlr_closed
theorem c987trrrl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trrrl.values = true := by
  decide +kernel
theorem c987trrrr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trrrr.values = true := by
  decide +kernel
theorem c987trrr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 128519981007) c987trrrl c987trrrr (by decide +kernel) c987trrrl_closed c987trrrr_closed
theorem c987trr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3907209167) c987trrl c987trrr (by decide +kernel) c987trrl_closed c987trrr_closed
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1441379077163) c987trl c987trr (by decide +kernel) c987trl_closed c987trr_closed
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2144530859278) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 18379437217
noncomputable def c988tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff30cccc0f330cfcc33c30000c330303c0c0fc30
noncomputable def c988tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd03034030d303340031cf3c333f0cffc000f1
noncomputable def c988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c988tll c988tlr
noncomputable def c988trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf32330c83c3230cc8c0320f334c3cd33f343032
noncomputable def c988trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc30c30f30c33030f03800030300c3f03
noncomputable def c988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c988trl c988trr
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c988t⟩
theorem c988tll_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tll.values = true := by
  decide +kernel
theorem c988tlr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tlr.values = true := by
  decide +kernel
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c988tll c988tlr (by decide +kernel) c988tll_closed c988tlr_closed
theorem c988trl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trl.values = true := by
  decide +kernel
theorem c988trr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trr.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c988trl c988trr (by decide +kernel) c988trl_closed c988trr_closed
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 523437217
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd0333433f00ffc000f10fcc030f0000c330300ccc03cf0
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c0c0e00c0c330300cc80f3203f34c032030c8300e
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 2) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
