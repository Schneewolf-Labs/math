import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c709M : Machine 4 := unpackMachine4 8459045497
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc33f008c0ef0cfc3103c4c3c00c003cf0f3002
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 8459045577
noncomputable def c710tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1dba437900998290de4000bba437900070290de4000000006000006edc180000a03437900970290de4
noncomputable def c710tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4bb200527e40ec80069f903b200527e405c80009990267ba43790000000328100016e0ca04004d21b9d9
noncomputable def c710tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40649690596) c710tlll c710tllr
noncomputable def c710tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbbb71438b998000302000a000143805cc3769f903b30dd27e52ecc3749f94cf30dd27e40550000302
noncomputable def c710tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4cd80053d080e60014f424b980053d08004d21bb3a0001486dc59d998000a1a0001486ece80e60006f42
noncomputable def c710tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27375382) c710tlrl c710tlrr
noncomputable def c710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321910487545) c710tll c710tlr
noncomputable def c710trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e67486e969d99d21ba529e67486e949d998000a524b990dd3d093364374f420013486dd3a7998000a52
noncomputable def c710trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10dd920c099ee9066e01550ddbdc80076e9066e001c0a419b8097029066e02660a419b80976e9066e
noncomputable def c710trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879901806) c710trll c710trlr
noncomputable def c710trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25dba7b2cc099829ecb3001dba7b2cc007029ecb3000a001b2ac002eedecab001c037b2cc097029ecb3
noncomputable def c710trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4cf30dd213c0ecc37484f4bb30dd213d33c801484f0172001a13c0ec801484f4bb2005213c05cc37484f
noncomputable def c710trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41320836275) c710trrl c710trrr
noncomputable def c710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70741543) c710trl c710trr
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61810888514) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x376e521b86ed0dd000a6e90052003400030000), (unpackWindows 10 3 5 0x133ca5d903b202e4099812e001c00240028000), c710t⟩
theorem c710tlll_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tlll.values = true := by
  decide +kernel
theorem c710tllr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tllr.values = true := by
  decide +kernel
theorem c710tll_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40649690596) c710tlll c710tllr (by decide +kernel) c710tlll_closed c710tllr_closed
theorem c710tlrl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tlrl.values = true := by
  decide +kernel
theorem c710tlrr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tlrr.values = true := by
  decide +kernel
theorem c710tlr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27375382) c710tlrl c710tlrr (by decide +kernel) c710tlrl_closed c710tlrr_closed
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321910487545) c710tll c710tlr (by decide +kernel) c710tll_closed c710tlr_closed
theorem c710trll_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trll.values = true := by
  decide +kernel
theorem c710trlr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trlr.values = true := by
  decide +kernel
theorem c710trl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879901806) c710trll c710trlr (by decide +kernel) c710trll_closed c710trlr_closed
theorem c710trrl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trrl.values = true := by
  decide +kernel
theorem c710trrr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trrr.values = true := by
  decide +kernel
theorem c710trr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41320836275) c710trrl c710trrr (by decide +kernel) c710trrl_closed c710trrr_closed
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70741543) c710trl c710trr (by decide +kernel) c710trl_closed c710trr_closed
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61810888514) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 8459045597
noncomputable def c711tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26f980067d99be60041f6400055832817cdecab2b30000000328101660001e65f37820cacc000acab2b3000280ccacc0000000060000032ac1802cde0832b30b37b2acacc
noncomputable def c711tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26f50010b3201506656cc9f37800081a000a0001038002b2ac40e9bd4001acca6f9d5957d901500000c0a6f9c1957d99be66655f64059c1957d901675655f64b378000302
noncomputable def c711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24051800025) c711tll c711tlr
noncomputable def c711trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x19956170001565585cb37b2ac5562cde0831559f37820c5567cdecab1559f3780008422cde03315580545595b3201510656cca6f54195b329bd55656cc9f3780cc556
noncomputable def c711trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x59d59563f9be756558fc059c19563f016600198fe6f9801063f9be706558fdf3782169ab2cdecada6adf3780d69ab000acada68cb3780d69ab2cde085a6adf37b2b69ab
noncomputable def c711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671115683) c711trl c711trr
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2677133630258) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5595832a665400832ac041803300030000), (unpackWindows 6 3 5 0x26f980b37cde59bc0028000), c711t⟩
theorem c711tll_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tll.values = true := by
  decide +kernel
theorem c711tlr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tlr.values = true := by
  decide +kernel
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24051800025) c711tll c711tlr (by decide +kernel) c711tll_closed c711tlr_closed
theorem c711trl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711trl.values = true := by
  decide +kernel
theorem c711trr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711trr.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671115683) c711trl c711trr (by decide +kernel) c711trl_closed c711trr_closed
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2677133630258) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 21259045237
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4cccf3300cc00c000cc0330cc
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fcc0ec3c7002f008c33
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 21259045277
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xbc3103c70f13333ccc00c00ccc330c31
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc33f0ccc3f3038033f00800ec03b033
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 21259045337
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0080f1f3c7c313333cccfcc7f0c0c30f0c30300300cc000cf0300cc
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cfff33f0ccf3330fff0ef038f0ef30b302fc0b0c23038c33
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 21259045377
noncomputable def c715tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc7ccc00c00cc3330c31
noncomputable def c715tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30b302fc0bc0233c7cf1c008302
noncomputable def c715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c715tll c715tlr
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffc3f3cfff330cccf3330fcc33fc380330c3bcc2303bc0e3c3bc33
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c715t⟩
theorem c715tll_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tll.values = true := by
  decide +kernel
theorem c715tlr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tlr.values = true := by
  decide +kernel
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c715tll c715tlr (by decide +kernel) c715tll_closed c715tlr_closed
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 21259045397
noncomputable def c716tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb55becfb548d62033ed50002becfb540150fb3ed5115880cfb54000000006000003ecf180000a033ed5175880cfb54
noncomputable def c716tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac6a033e2c4a8a80cf8b1aaea033e2c400059e32815d62fb3ed52358becfb540000000ca0405a8000899
noncomputable def c716tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192053504852) c716tlll c716tllr
noncomputable def c716tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2becf40e2d620000c0a3588000302000a000103805abecf5d9aaeafb3e2c6b1abecf8b1ac6a00023240540000302
noncomputable def c716tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d6267db0f915899f6c3e5d6267db0f805419f6c3e4562001b0f97588006c3e8d62001b0f8b5599f6c3e
noncomputable def c716tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962453694746) c716tlrl c716tlrr
noncomputable def c716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724438939825) c716tll c716tlr
noncomputable def c716trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2abc3ecf65aaaf0033d96ab1c00cf65a2a30fb3d96a358d9f6c3e2d5767db0f9158d9f6c3e5d6367db0f8a8c00cf65a
noncomputable def c716trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a2a67d9f1c05a80067c7ac6a0019f1c002d9f6aa3000067d9e5c00059f6797000a001aa8c05ad9f67af
noncomputable def c716trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962519553626) c716trll c716trlr
noncomputable def c716trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d6267b2b8cb5599ecae3456267b2b8eb1ad9f67c7ac6a67d9f1ca8ad9f67c7aaeb67d9f1c05419ecae3
noncomputable def c716trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d62004ab8d1588012ae35d62004ab8d758d9ecae3015167b2b8cb55d9ecae3456367b2b8e358d9ecae3
noncomputable def c716trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2428965407459) c716trrl c716trrr
noncomputable def c716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936308459463) c716trl c716trr
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22642912318) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2cfb19f67d9e033c0030000), (unpackWindows 11 3 5 0x158d6aba9515016b1ac5758a2b12d5602a00028000), c716t⟩
theorem c716tlll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlll.values = true := by
  decide +kernel
theorem c716tllr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tllr.values = true := by
  decide +kernel
theorem c716tll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192053504852) c716tlll c716tllr (by decide +kernel) c716tlll_closed c716tllr_closed
theorem c716tlrl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlrl.values = true := by
  decide +kernel
theorem c716tlrr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlrr.values = true := by
  decide +kernel
theorem c716tlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962453694746) c716tlrl c716tlrr (by decide +kernel) c716tlrl_closed c716tlrr_closed
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724438939825) c716tll c716tlr (by decide +kernel) c716tll_closed c716tlr_closed
theorem c716trll_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trll.values = true := by
  decide +kernel
theorem c716trlr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trlr.values = true := by
  decide +kernel
theorem c716trl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962519553626) c716trll c716trlr (by decide +kernel) c716trll_closed c716trlr_closed
theorem c716trrl_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trrl.values = true := by
  decide +kernel
theorem c716trrr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trrr.values = true := by
  decide +kernel
theorem c716trr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2428965407459) c716trrl c716trrr (by decide +kernel) c716trrl_closed c716trrr_closed
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 2) c716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936308459463) c716trl c716trr (by decide +kernel) c716trl_closed c716trr_closed
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 2) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22642912318) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 21259045477
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30ccc0ef03bc33c00bc3103c4cfc00c00fcf3f3c02
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 21259045497
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc33f008c0ef0cfc3103c4cfc00c00fcf3f3002
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 21259045537
noncomputable def c719tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4294033f79000000032812a14033f792e8519fbaa8000a033f792e8500cfde4bdd067eeaa0b7419fbaa845d067eeaa000019fb694000000006000003f6d180015067eeaa0a8519fbaa8
noncomputable def c719tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2f743f75ba942b20002324b743f75ba9bdeefdd6e840543f75ba945d0fdd6ea6e8bbf75ba12deefdd6e8405bbf75ba101720002264002bf75ba12a2efdd6e8517bbf75ba1
noncomputable def c719tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 114963073) c719tll c719tlr
noncomputable def c719trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8b99fb456ba2e67ed1590a50006e3e015067ed4dae850006e3e016e67ed158002bf6d40e42b80002469598800030201500000c08b988000302000a00010394ae000091a
noncomputable def c719trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e850012cf34294004b3cd4ac80067c701720019f1d0ac80067c72a14004b3cef7400cf56e2a14033d5b8b7400cf56e45ee67ed15af7b99fb45645d0033d5b80028006ca3
noncomputable def c719tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789093266518) c719trl c719trr
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1420694653129) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19fb019efdb40030000), (unpackWindows 18 3 5 0x14aca15901737bdd17b96f7ba2e545c05ba14aba14542af7422e82dd002a00028000), c719t⟩
theorem c719tll_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tll.values = true := by
  decide +kernel
theorem c719tlr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tlr.values = true := by
  decide +kernel
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 114963073) c719tll c719tlr (by decide +kernel) c719tll_closed c719tlr_closed
theorem c719trl_closed : every (GhostNGram.checkLocal c719M c719S 2) c719trl.values = true := by
  decide +kernel
theorem c719trr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719trr.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 2) c719tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789093266518) c719trl c719trr (by decide +kernel) c719trl_closed c719trr_closed
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 2) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1420694653129) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 21259045577
noncomputable def c720tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9b320002744004da3b9997332000274405c8000999ccd9bb477900000003281001268ee6640e66ed1de4ccd803477900006ed1de40398034779000000001800001bb4769000280d1de44cd803477913366ed1de4
noncomputable def c720tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19999a3bb32026668eecc81999a3bb329b3800028680001a3b716733800028680071a3bb32000168ecc08b99800030266660000c0800cda3b9d99b3368ee74400c9a3b9d901540000c08002800050e
noncomputable def c720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2666262673873) c720tll c720tlr
noncomputable def c720trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x667bb459b999980d166e0267bb459b809980d166e9b3968ee96800700d166e066603459bb3364776e46ccd8001b9193364776e460398001b918099da3bb32066768eecc9999da3bb324cd8001b91a6ce1a3ba5a
noncomputable def c720trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33364774cf3ccd800533cd3364774cf3039800533cdcccc7768cf9b331dda33d3360014cf300131dda33dccc80068cf9b32001a33c0004776cbb00011d9920c0028006cab0172001a33c00cc7768cf
noncomputable def c720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1759307961966) c720trl c720trr
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973664562) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x168ecd1dc776dda203440030000), (unpackWindows 14 3 5 0x26ccb9990172006599983330266003b336266c039800240028000), c720t⟩
theorem c720tll_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tll.values = true := by
  decide +kernel
theorem c720tlr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tlr.values = true := by
  decide +kernel
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2666262673873) c720tll c720tlr (by decide +kernel) c720tll_closed c720tlr_closed
theorem c720trl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trl.values = true := by
  decide +kernel
theorem c720trr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trr.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1759307961966) c720trl c720trr (by decide +kernel) c720trl_closed c720trr_closed
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973664562) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 8523045237
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0e30cf00200c000c03c7c02
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 8523045257
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc023038c3303c700200c000c00c4c02
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 8523045277
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f303803330cf00230080f100c000c000bc02
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 8523045297
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc0e00ccc33c008c0200c000c03c7c02
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 8523045337
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0e30cf00200c000c03c7c02
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 8523045357
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303fc023038c3303c700200c000c00c4c02
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 8523045377
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f303803330cf00230080f100c000c000bc02
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 8523045397
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc0e00ccc33c008c0200c000c03c7c02
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 8523045457
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff008c0e30cc0f100c003c30c7002
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 8523045477
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc0e30cc00fc008c0200c003c03c7c02
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 8523045497
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0e30cf00200c003c03c7c02
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 8523045557
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0e30cf00200c003c03c7c02
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 8523045577
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c2cc0bf02030b00200c003c03c7c02
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3cccc0f0c3cc33f308c0e3c38333
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 8523045597
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f3038c3303cf00200c003c03c7c02
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 9803093217
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0e30cf00200c00f10037c02
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 9803173217
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30008003dc000800f1000c000f00c0c403f1
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c30333003c30ce3c008c00e0c038c033
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 21323045237
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff008c0e30cc0f100c000c0333002
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 21323045337
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf3330fcf0ef308c0e30cff02f00b30203c40300cc00ccc00b0c2
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 21323045477
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0e30cf00200c00fc03c7c02
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 21323045497
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0e30cf00200c00fc03c7c02
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 22603093217
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcf3330fcf0ef308c0e30cff02f00b30203340300cc00f1c00b0c2
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 22603173217
noncomputable def c742tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2689ae2b8a0000aebae2826862e2b8a02a26b8ae281889ae2b8a0000ab8ae280a862e2b8a0000000006000002e2b1800000ebac6018862e2b8a0
noncomputable def c742tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x175c565400045632810001758ca0400045715956226ebae282689baeb8a06218ebae2826863aeb8a02a26ebae2800000003281
noncomputable def c742tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723226900640) c742tlll c742tllr
noncomputable def c742tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5445715cd431115c573405401d79b14310075e6c513401d79b1015175c66c50c45d719b1015115c66c50c445719b144d115c66c51345d719b1
noncomputable def c742tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaebad0380540000302000a0001038002ae2b40e0150075d7350c401d75cd015175c57350c45d715cd44d175c573513401d75cd
noncomputable def c742tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1182262564301) c742tlrl c742tlrr
noncomputable def c742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1930645) c742tll c742tlr
noncomputable def c742trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10ca800073a44ea0001ce805401d762e4310075d8b913401d762e015175c58b90c45d7162e015115c58b90c4457162e44d115c58b91345d7162e
noncomputable def c742trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a18ebad11a689ae2b4462a18ebad1198863aeb4469a18b8ad118a89ae2b44644f00001ce8a862e2b4466218b8ad119889ae2b446
noncomputable def c742trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1154272462650) c742trll c742trlr
noncomputable def c742trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800ebd72a18003af5d889800ec5e9a26003b1780028006aa36218003b17a686000ec5e6226ebad11a689baeb4462a18003b178a89800ec5e
noncomputable def c742trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a26003ab8e686000eae32a26003ab8d889800eae39a26003af5ca86000eae39a18003af5ca89800ebd76226003af5d886000eae3
noncomputable def c742trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1685237853143) c742trrl c742trrr
noncomputable def c742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724166423622) c742trl c742trr
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24293410586) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x75eeb8c571001cebad7158000), (unpackWindows 11 3 5 0x1344d88995139a18c430a862268431002a00028000), c742t⟩
theorem c742tlll_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tlll.values = true := by
  decide +kernel
theorem c742tllr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tllr.values = true := by
  decide +kernel
theorem c742tll_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723226900640) c742tlll c742tllr (by decide +kernel) c742tlll_closed c742tllr_closed
theorem c742tlrl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tlrl.values = true := by
  decide +kernel
theorem c742tlrr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tlrr.values = true := by
  decide +kernel
theorem c742tlr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1182262564301) c742tlrl c742tlrr (by decide +kernel) c742tlrl_closed c742tlrr_closed
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1930645) c742tll c742tlr (by decide +kernel) c742tll_closed c742tlr_closed
theorem c742trll_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trll.values = true := by
  decide +kernel
theorem c742trlr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trlr.values = true := by
  decide +kernel
theorem c742trl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1154272462650) c742trll c742trlr (by decide +kernel) c742trll_closed c742trlr_closed
theorem c742trrl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trrl.values = true := by
  decide +kernel
theorem c742trrr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trrr.values = true := by
  decide +kernel
theorem c742trr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1685237853143) c742trrl c742trrr (by decide +kernel) c742trrl_closed c742trrr_closed
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724166423622) c742trl c742trr (by decide +kernel) c742trl_closed c742trr_closed
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24293410586) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 1035045237
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c008c0e033003000300f1
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 1035053257
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c008c0e03c4030033000d
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 1035093257
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c008c0e03c4030033000d
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 1035109257
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3008cc02c000803cd00008c0020003400f100fc430f0000c000f0003300c0d
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc330f0cc3033000ccc033030cccc0e0f038c00ec3c08cf020c03830ce
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 2) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 2) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 1035117257
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cdc000800f100fc4000d033c03cf0000c000f00c3c000cc
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3333ccc0033300cc303333c3830cec0f08c00e0c0383cce
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 1035157257
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33c008c0e03c4030033003d
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 1035189257
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc030b0cc23000803fdc000800c200fc400cc003c40cf0000c030f00f3c0003d
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccccf3300cccc0330c0ccc3330c338c30e33c38c00e03f0b0fc20c0383cce
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 2) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 2) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 1035109277
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330080f020300b00023000b0c0200f3400f100fc430f0000c000f0003300002
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330cc3c330c0cc0033300cc0c330f0380c0e33038c00e33c08000e0c03830ce
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 2) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 2) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 1035117277
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0008c00200fc403cd000083cf00033030f0000c000f0033c000f1
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3333ccc0033300cc303333c3830ce00038c00e0c0383cce
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 2) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 2) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 1035189277
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc002c0f08000200fc403fdc00083cf00033030f0000c000f0033c000f1
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccccf33000ccc0330c0cccf0e0c338c00ec3f08000e0c0383cce
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 1035197277
noncomputable def c753tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x537789500014db4a0400047778950000000ca055cc829bba800000a6dae00004523281000a0a6eea15c95e3bba8573378eeea000000db714000000006000005e29180000b78eeea15c9029bba8
noncomputable def c753tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0001438002de2950ecab94dde394aae53778e592b94dde394055000030292b91dde3972ae5377cc92ab91dde394aae5377cc992b91ddf3272ae4777cc992b94ddf3272ae47778e5
noncomputable def c753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733977476297) c753tll c753tlr
noncomputable def c753trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15cc829b55e573378ed5795c9029b55ecab80002948aae0000a5292b800029495c95e3b55e92b94dde51b2ae47779462ab94dde518aae47779460155bbc7898002829b53692b91dde51b2ae5377946
noncomputable def c753trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe65400537cc0070014df3015400537cf9256ef1df3e655bbc77cf9250014df3000a001b6af9950014e6e0001bbc520c0550014e6ee495bbc79bb9956ef1e6ee49400539b80556ef1df3
noncomputable def c753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1879076462) c753trl c753trr
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63887641114) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x29bbc774dde3bb8014dde378a40030000), (unpackWindows 11 3 5 0x195724ae155c5732ae48007732ae49402a80028000), c753t⟩
theorem c753tll_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tll.values = true := by
  decide +kernel
theorem c753tlr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tlr.values = true := by
  decide +kernel
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733977476297) c753tll c753tlr (by decide +kernel) c753tll_closed c753tlr_closed
theorem c753trl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753trl.values = true := by
  decide +kernel
theorem c753trr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753trr.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1879076462) c753trl c753trr (by decide +kernel) c753trl_closed c753trr_closed
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63887641114) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 2315045297
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3038c3303c40300333002
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 3595045297
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e30cc0f100c00cc00c7002
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 8715045297
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3038c3303c40300333002
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 9995045297
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e30cc0f100c00cc00c7002
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 16395045297
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4ccc00c00ccc333ccc
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30ffc33f008c0e30cc03f
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 17675045297
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e30cf00200c00cc03c4c02
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 18955045297
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3038c3303c40300333002
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 22795045297
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f3038c3303c40300333002
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 1035045337
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333ccf0c23038f0e03c700200c03300333302
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 3595045357
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3308c0e30cc0f100c00cc0cc7002
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 8715045357
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf330c3cf0e3308c0e30cf002cc0833100c00cc03c70c2
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 9995045357
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0b002300833100c00cc00c40f1
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf33003cf0ec308cc23038c33
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 17675045357
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3308c0e30cc0f100c00cc0cc7002
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 18955045357
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30cfcc333f08c0e33cc0f1c0083cc00c00cc0cc4cc2
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 22795045357
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf330cfcf0e3308c0e30cf002cc0833100c00cc03c70c2
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 1035053377
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330080302c0008c002c300800f100fc430f0000c000f00033003cd
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc330f0ccc0330c0cc0c33330383c0e30c08c00e0c03830ce
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 1035069377
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303023300803020300b00023000b0c0200f3400f100fc430f0000c000f0003300002
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330cc3c330c0cc0033300cc0c3300338cc0e0f038300e00038c00e0303830ce
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 1035093377
noncomputable def c771tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f100f340ccc003c40cf10c3c03cf0000c00f30003c000cc
noncomputable def c771tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3030b0f0233c0b00c200c0b03023000b0c0233008c302
noncomputable def c771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c771tll c771tlr
noncomputable def c771trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0e0fc383c0e30c38330e30038300e3330b03c230f08cc0e
noncomputable def c771trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcccc3330cccccf33030cccc330f338c0330c0cc3c33
noncomputable def c771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c771trl c771trr
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199874) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c771t⟩
theorem c771tll_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tll.values = true := by
  decide +kernel
theorem c771tlr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tlr.values = true := by
  decide +kernel
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c771tll c771tlr (by decide +kernel) c771tll_closed c771tlr_closed
theorem c771trl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771trl.values = true := by
  decide +kernel
theorem c771trr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771trr.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c771trl c771trr (by decide +kernel) c771trl_closed c771trr_closed
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199874) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 1035109377
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x302c0c0b0c02c0008c0023300800f100fc430f0000c000f00033003cd
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc330f0cc30330c338c033030cc300e33038cf0203c0b0f02300383c0e
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 3 3 2 0x3300), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 2) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 2) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 1035117377
noncomputable def c773tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd0033000f100fc40cf0000c000f00c3c03cf0
noncomputable def c773tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c08c302c3c0803023000b0c023300b0302
noncomputable def c773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c773tll c773tlr
noncomputable def c773trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ce0f038c30e33c38300ec330b03c230038cc0e
noncomputable def c773trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cccc33303ccccc33300cc3033030cc3c33
noncomputable def c773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c773trl c773trr
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c773t⟩
theorem c773tll_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tll.values = true := by
  decide +kernel
theorem c773tlr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tlr.values = true := by
  decide +kernel
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c773tll c773tlr (by decide +kernel) c773tll_closed c773tlr_closed
theorem c773trl_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trl.values = true := by
  decide +kernel
theorem c773trr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773trr.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 2) c773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c773trl c773trr (by decide +kernel) c773trl_closed c773trr_closed
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 2) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 1035133377
noncomputable def c774tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10033030cc0f3300cf0000c000f00c3c03cf0
noncomputable def c774tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c080302c0c0b0c0200ff7000230008cc02
noncomputable def c774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c774tll c774tlr
noncomputable def c774trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30e330383c0e00c38c00ec03080cc2c3308300e
noncomputable def c774trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ccc3c3300ccc0c330f338c0330c0cccc33
noncomputable def c774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c774trl c774trr
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c774t⟩
theorem c774tll_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tll.values = true := by
  decide +kernel
theorem c774tlr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tlr.values = true := by
  decide +kernel
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c774tll c774tlr (by decide +kernel) c774tll_closed c774tlr_closed
theorem c774trl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trl.values = true := by
  decide +kernel
theorem c774trr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trr.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c774trl c774trr (by decide +kernel) c774trl_closed c774trr_closed
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 1035149377
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330080302c0008c002c300800f100fc430f0000c000f00033003fd
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc330f0ccc0330c0cc0c33330383c0e30c08c00e0c03830ce
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 2) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 1035173377
noncomputable def c776tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aaefabeaa0aa83eafaa882a0fabeaa2ea83eafaa800019abc60000000d96140000000060000030c91800000fabc600002beafaa8
noncomputable def c776tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aa0c966aa20abe6afaa8baaf9abeaa0002b259aa882a19abeaa2ea866afaa8baaefabeaa0002e6afaa82aa19abeaa0aabe6afaa8
noncomputable def c776tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245125667496) c776tlll c776tllr
noncomputable def c776tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15557d6f0400055e3281000157d5e540004b35795baaec966aa00000003281baa0c966aa0aabb259aa882aec966aa00001923281
noncomputable def c776tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15054b357dd541557d5f7557555f57dd01552cd5f755754b35bc155d557d6f040554b35bc154152cd6f0405555f57dd
noncomputable def c776tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444541324225) c776tlrl c776tlrr
noncomputable def c776tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244173208232) c776tll c776tlr
noncomputable def c776trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x541557d60f8aad1b2c91a0155961b49805555f583e000ac325438002beaf50e01540000c080001b2c302000a0001438002e6af50e
noncomputable def c776trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaabbeaf5562aa0fabd55a0a83eaf556baa0fabd55a0ad1b2c94a01552cd60f95054b3583e55d52cd60faead1b2c94a
noncomputable def c776trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474606094398) c776trll c776trlr
noncomputable def c776trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa0c96555aeabe6af5562aa0c96555a0a83259556baa19abd558aabe6af556baaefabd558aa866af55682a19abd55a0abe6af556
noncomputable def c776trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15756592ceb000a001b2ac0556592ceb5415964b3ad5756592d6682aec96555aeabb2595565415964b5980006586483
noncomputable def c776trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733284242774) c776trrl c776trrr
noncomputable def c776tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245125666134) c776trl c776trr
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474594822109) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x64b2036659ad5f5cb259abdf579b2c619396180030000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c776t⟩
theorem c776tlll_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tlll.values = true := by
  decide +kernel
theorem c776tllr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tllr.values = true := by
  decide +kernel
theorem c776tll_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245125667496) c776tlll c776tllr (by decide +kernel) c776tlll_closed c776tllr_closed
theorem c776tlrl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tlrl.values = true := by
  decide +kernel
theorem c776tlrr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tlrr.values = true := by
  decide +kernel
theorem c776tlr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444541324225) c776tlrl c776tlrr (by decide +kernel) c776tlrl_closed c776tlrr_closed
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244173208232) c776tll c776tlr (by decide +kernel) c776tll_closed c776tlr_closed
theorem c776trll_closed : every (GhostNGram.checkLocal c776M c776S 2) c776trll.values = true := by
  decide +kernel
theorem c776trlr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776trlr.values = true := by
  decide +kernel
theorem c776trl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474606094398) c776trll c776trlr (by decide +kernel) c776trll_closed c776trlr_closed
theorem c776trrl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776trrl.values = true := by
  decide +kernel
theorem c776trrr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776trrr.values = true := by
  decide +kernel
theorem c776trr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733284242774) c776trrl c776trrr (by decide +kernel) c776trrl_closed c776trrr_closed
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245125666134) c776trl c776trr (by decide +kernel) c776trl_closed c776trr_closed
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 2) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474594822109) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
